import Target
import Mathlib

def inWordAlphabet {G : Type} [Group G] (S : Set G) (a : G) : Prop :=
  a ∈ S ∨ a⁻¹ ∈ S

def productAlphabet {G H : Type} [Group G] [Group H] (S : Set G) (T : Set H) : Set (G × H) :=
  (fun g => (g, (1 : H))) '' S ∪ (fun h => ((1 : G), h)) '' T

theorem in_product_alphabet {G H : Type} [Group G] [Group H] {S : Set G} {T : Set H}
    (g : G × H) : inWordAlphabet (productAlphabet S T) g ↔
      (inWordAlphabet S g.1 ∧ g.2 = 1) ∨ (g.1 = 1 ∧ inWordAlphabet T g.2) := by
  rcases g with ⟨a,b⟩
  have left (x : G) (y : H) :
      (x, y) ∈ (fun z : G => (z, (1 : H))) '' S ↔ x ∈ S ∧ y = 1 := by
    constructor
    · rintro ⟨z, hz, eq⟩
      obtain ⟨rfl, h⟩ := Prod.mk.inj eq
      exact ⟨hz, h.symm⟩
    · rintro ⟨hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  have right (x : G) (y : H) :
      (x, y) ∈ (fun z : H => ((1 : G), z)) '' T ↔ x = 1 ∧ y ∈ T := by
    constructor
    · rintro ⟨z, hz, eq⟩
      obtain ⟨h, rfl⟩ := Prod.mk.inj eq
      exact ⟨h.symm, hz⟩
    · rintro ⟨rfl, hy⟩
      exact ⟨y, hy, rfl⟩
  simp only [inWordAlphabet, productAlphabet, Set.mem_union, Prod.inv_mk, left, right,
    inv_eq_one]
  tauto

private theorem split_product_word {G H : Type} [Group G] [Group H] (S : Set G) (T : Set H)
    (w : List (G × H)) (valid : ∀ x ∈ w, inWordAlphabet (productAlphabet S T) x) :
    ∃ u : List G, ∃ v : List H, u.length + v.length ≤ w.length ∧
      u.prod = w.prod.1 ∧ v.prod = w.prod.2 ∧
      (∀ x ∈ u, inWordAlphabet S x) ∧ (∀ y ∈ v, inWordAlphabet T y) := by
  induction w with
  | nil => exact ⟨[], [], by simp, rfl, rfl, by simp, by simp⟩
  | cons g w ih =>
    obtain ⟨u, v, length, first, second, validFirst, validSecond⟩ :=
      ih (fun x hx => valid x (List.mem_cons_of_mem _ hx))
    rcases (in_product_alphabet g).1 (valid g List.mem_cons_self) with ⟨hx, zeroY⟩ | ⟨zeroX, hy⟩
    · refine ⟨g.1 :: u, v, ?_, ?_, ?_, ?_, validSecond⟩
      · simp only [List.length_cons]
        omega
      · simp [first]
      · simp [second, zeroY]
      · intro x hx'
        rcases List.mem_cons.mp hx' with rfl | h
        · exact hx
        · exact validFirst x h
    · refine ⟨u, g.2 :: v, ?_, ?_, ?_, validFirst, ?_⟩
      · simp only [List.length_cons]
        omega
      · simp [first, zeroX]
      · simp [second]
      · intro y hy'
        rcases List.mem_cons.mp hy' with rfl | h
        · exact hy
        · exact validSecond y h

private theorem product_word_from_axes {G H : Type} [Group G] [Group H]
    (S : Set G) (T : Set H) (u : List G) (v : List H)
    (validU : ∀ x ∈ u, inWordAlphabet S x) (validV : ∀ x ∈ v, inWordAlphabet T x) :
    ∃ w : List (G × H), w.length = u.length + v.length ∧
      w.prod = (u.prod, v.prod) ∧ ∀ x ∈ w, inWordAlphabet (productAlphabet S T) x := by
  let left : G →* G × H := MonoidHom.inl G H
  let right : H →* G × H := MonoidHom.inr G H
  refine ⟨u.map left ++ v.map right, by simp, ?_, ?_⟩
  · rw [List.prod_append, ← map_list_prod, ← map_list_prod]
    simp [left, right]
  · intro x mem
    rcases List.mem_append.mp mem with hl | hr
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl
      exact (in_product_alphabet _).2 (Or.inl ⟨validU y hy, rfl⟩)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
      exact (in_product_alphabet _).2 (Or.inr ⟨rfl, validV y hy⟩)

theorem wordMetricFor_product_sum {G H : Type} [Group G] [Group H]
    {d : G → G → ℕ} {e : H → H → ℕ}
    (gd : wordMetricFor G d) (he : wordMetricFor H e) :
    wordMetricFor (G × H) (fun x y => d x.1 y.1 + e x.2 y.2) := by
  obtain ⟨S, finS, wordsS⟩ := gd
  obtain ⟨T, finT, wordsT⟩ := he
  refine ⟨productAlphabet S T, (finS.image _).union (finT.image _), ?_⟩
  intro x y n
  constructor
  · intro bound
    obtain ⟨u, hu, prodU, validU⟩ := (wordsS x.1 y.1 _).1 le_rfl
    obtain ⟨v, hv, prodV, validV⟩ := (wordsT x.2 y.2 _).1 le_rfl
    obtain ⟨w, length, prod, valid⟩ := product_word_from_axes S T u v validU validV
    refine ⟨w, ?_, ?_, valid⟩
    · rw [length]
      exact (Nat.add_le_add hu hv).trans bound
    · rw [prod, prodU, prodV]
      rfl
  · rintro ⟨w, length, prod, valid⟩
    obtain ⟨u, v, size, prodU, prodV, validU, validV⟩ := split_product_word S T w valid
    have hu := (wordsS x.1 y.1 u.length).2
      ⟨u, le_rfl, prodU.trans (congrArg Prod.fst prod), validU⟩
    have hv := (wordsT x.2 y.2 v.length).2
      ⟨v, le_rfl, prodV.trans (congrArg Prod.snd prod), validV⟩
    exact (Nat.add_le_add hu hv).trans (size.trans length)

#print axioms wordMetricFor_product_sum

theorem wordMetricFor_self_zero {G : Type} [Group G] {d : G → G → ℕ}
    (h : wordMetricFor G d) (x : G) : d x x = 0 := by
  obtain ⟨S, _, words⟩ := h
  exact Nat.le_zero.mp ((words x x 0).mpr ⟨[], by simp, by simp, by simp⟩)

theorem wordMetricFor_triangle_nat {G : Type} [Group G] {d : G → G → ℕ}
    (h : wordMetricFor G d) (x y z : G) : d x z ≤ d x y + d y z := by
  obtain ⟨S, _, words⟩ := h
  obtain ⟨u, hlenU, hprodU, hlettersU⟩ := (words x y _).mp le_rfl
  obtain ⟨v, hlenV, hprodV, hlettersV⟩ := (words y z _).mp le_rfl
  apply (words x z _).mpr
  refine ⟨u ++ v, by simpa only [List.length_append] using Nat.add_le_add hlenU hlenV,
    ?_, ?_⟩
  · rw [List.prod_append, hprodU, hprodV]
    group
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hlettersU a ha
    · exact hlettersV a ha

private theorem wordMetricFor_reverse_le {G : Type} [Group G] {d : G → G → ℕ}
    (metric : wordMetricFor G d) (x y : G) : d y x ≤ d x y := by
  obtain ⟨S,_,words⟩ := metric
  obtain ⟨w,length,product,letters⟩ := (words x y _).mp le_rfl
  refine (words y x _).mpr ⟨(w.map fun g => g⁻¹).reverse, by simpa using length,?_,?_⟩
  · rw [← List.prod_inv_reverse, product, mul_inv_rev, inv_inv]
  · intro g mem
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp mem)
    simpa only [inv_inv] using (letters z hz).symm

theorem wordMetricFor_symmetric {G : Type} [Group G] {d : G → G → ℕ}
    (metric : wordMetricFor G d) (x y : G) : d x y = d y x :=
  le_antisymm (wordMetricFor_reverse_le metric y x) (wordMetricFor_reverse_le metric x y)
