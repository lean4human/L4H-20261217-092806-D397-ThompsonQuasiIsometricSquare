import WordMetrics

open scoped Finset

namespace ThompsonSquareGrowth

variable {G : Type} [Group G]

theorem word_ball_finite {d : G → G → ℕ} (hd : wordMetricFor G d) (n : ℕ) :
    Set.Finite {x : G | d 1 x ≤ n} := by
  classical
  obtain ⟨S, finiteS, words⟩ := hd
  let alphabet := S ∪ Inv.inv '' S
  have : Finite alphabet := (finiteS.union (finiteS.image Inv.inv)).to_subtype
  let products (p : Σ i : Fin (n + 1), Fin i.val → alphabet) : G :=
    (List.ofFn fun j => (p.2 j).val).prod
  apply (Set.finite_range products).subset
  intro x hx
  obtain ⟨w, hw, value, allowed⟩ := (words 1 x n).mp hx
  have signed (i : Fin w.length) : w.get i ∈ alphabet := by
    rcases allowed (w.get i) (List.get_mem _ _) with left | right
    · exact Or.inl left
    · exact Or.inr ⟨(w.get i)⁻¹, right, inv_inv _⟩
  refine ⟨⟨⟨w.length, by omega⟩, fun i => ⟨w.get i, signed i⟩⟩, ?_⟩
  simpa [products] using value

noncomputable def wordBall {d : G → G → ℕ} (hd : wordMetricFor G d) (n : ℕ) : Finset G :=
  (word_ball_finite hd n).toFinset

@[simp] theorem mem_wordBall {d : G → G → ℕ} (hd : wordMetricFor G d) (n : ℕ) (x : G) :
    x ∈ wordBall hd n ↔ d 1 x ≤ n := Set.Finite.mem_toFinset _

theorem wordMetric_dist_one {d : G → G → ℕ} (hd : wordMetricFor G d) (x y : G) :
    d x y = d 1 (x⁻¹ * y) := by
  obtain ⟨S, _, words⟩ := hd
  have compare (n : ℕ) : d x y ≤ n ↔ d 1 (x⁻¹ * y) ≤ n := by
    rw [words, words, inv_one, one_mul]
  exact le_antisymm ((compare _).mpr le_rfl) ((compare _).mp le_rfl)

theorem card_wordBall_add_le_mul {d : G → G → ℕ} (hd : wordMetricFor G d) (m n : ℕ) :
    #(wordBall hd (m + n)) ≤ #(wordBall hd m) * #(wordBall hd n) := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_surjOn (fun xy : G × G => xy.1 * xy.2)
  intro x hx
  have distance := (mem_wordBall hd _ x).mp hx
  have hd' := hd
  obtain ⟨S, _, words⟩ := hd'
  obtain ⟨w, length, value, legal⟩ := (words 1 x (m + n)).mp distance
  let u := w.take m
  let v := w.drop m
  refine ⟨(u.prod, v.prod), ?_, ?_⟩
  · apply Finset.mem_product.mpr
    constructor
    · apply (mem_wordBall hd _ _).mpr
      apply (words 1 _ m).mpr
      exact ⟨u, by simp [u], by simp, fun z hz => legal z (List.mem_of_mem_take hz)⟩
    · apply (mem_wordBall hd _ _).mpr
      apply (words 1 _ n).mpr
      refine ⟨v, ?_, by simp, fun z hz => legal z (List.mem_of_mem_drop hz)⟩
      simp only [v, List.length_drop]
      omega
  · change u.prod * v.prod = x
    rw [← List.prod_append, List.take_append_drop]
    simpa using value

theorem arbitrarily_large_wordBalls [Infinite G] {d : G → G → ℕ}
    (hd : wordMetricFor G d) (size : ℕ) : ∃ n, size ≤ #(wordBall hd n) := by
  classical
  let embed : Fin size ↪ G :=
    ⟨fun i => Infinite.natEmbedding G i, fun _ _ same =>
      Fin.ext ((Infinite.natEmbedding G).injective same)⟩
  let positions := Finset.univ.map embed
  refine ⟨positions.sup (d 1), ?_⟩
  have pos_in_ball : positions ⊆ wordBall hd (positions.sup (d 1)) := by
    intro x hx
    exact (mem_wordBall hd _ _).mpr (Finset.le_sup hx)
  have := Finset.card_le_card pos_in_ball
  simpa [positions] using this

noncomputable def cutoffBall {d : G → G → ℕ} (hd : wordMetricFor G d) (n k : ℕ) :
    Finset (G × G) :=
  (wordBall (wordMetricFor_product_sum hd hd) n).filter (fun pair => d 1 pair.1 ≤ k)

theorem cutoff_ball_grows [Infinite G] {d : G → G → ℕ} (hd : wordMetricFor G d)
    (m : ℕ) : ∃ k, ∀ n ≥ k, m * #(wordBall hd n) ≤ 2 * #(cutoffBall hd n k) := by
  classical
  induction m with
  | zero => exact ⟨0, fun _ _ => by simp⟩
  | succ m ih =>
    obtain ⟨k, previous⟩ := ih
    obtain ⟨l, double⟩ := arbitrarily_large_wordBalls hd (2 * #(wordBall hd k))
    let k' := max k l
    have before : k ≤ k' := le_max_left _ _
    have grow : 2 * #(wordBall hd k) ≤ #(wordBall hd k') :=
      double.trans (Finset.card_le_card fun p hp =>
        (mem_wordBall hd _ _).mpr (((mem_wordBall hd _ _).mp hp).trans (le_max_right _ _)))
    refine ⟨k', fun n hn => ?_⟩
    let shell := wordBall hd k' \ wordBall hd k
    let extra := shell ×ˢ wordBall hd (n - k')
    have disjoint : Disjoint (cutoffBall hd n k) extra := by
      rw [Finset.disjoint_left]
      intro pair a b
      have low := (Finset.mem_filter.mp a).2
      have high := (Finset.mem_sdiff.mp (Finset.mem_product.mp b).1).2
      exact high ((mem_wordBall hd _ _).mpr low)
    have in_cutoff : cutoffBall hd n k ∪ extra ⊆ cutoffBall hd n k' := by
      intro pair mem
      rcases Finset.mem_union.mp mem with earlier | later
      · obtain ⟨inside, low⟩ := Finset.mem_filter.mp earlier
        exact Finset.mem_filter.mpr ⟨inside, low.trans before⟩
      · obtain ⟨x, y⟩ := Finset.mem_product.mp later
        have first := (mem_wordBall hd _ _).mp (Finset.mem_sdiff.mp x).1
        have second := (mem_wordBall hd _ _).mp y
        apply Finset.mem_filter.mpr
        refine ⟨(mem_wordBall _ _ _).mpr ?_, first⟩
        change d 1 pair.1 + d 1 pair.2 ≤ n
        omega
    have previousBound := previous n (before.trans hn)
    have count := Finset.card_le_card in_cutoff
    rw [Finset.card_union_of_disjoint disjoint] at count
    have sub : wordBall hd k ⊆ wordBall hd k' := fun x hx =>
      (mem_wordBall hd _ _).mpr (((mem_wordBall hd _ _).mp hx).trans before)
    have shellBound : #(wordBall hd k') ≤ 2 * #shell := by
      dsimp [shell]
      rw [Finset.card_sdiff_of_subset sub]
      omega
    have nextBound := card_wordBall_add_le_mul hd k' (n - k')
    rw [Nat.add_sub_of_le hn] at nextBound
    have extraBound : #(wordBall hd n) ≤ 2 * #extra := by
      dsimp [extra]
      rw [Finset.card_product, ← Nat.mul_assoc]
      exact nextBound.trans (Nat.mul_le_mul_right _ shellBound)
    rw [Nat.succ_mul]
    omega

end ThompsonSquareGrowth
