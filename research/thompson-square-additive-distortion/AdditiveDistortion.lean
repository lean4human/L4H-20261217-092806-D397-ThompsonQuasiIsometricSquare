import BallGrowth

open scoped Finset

namespace ThompsonSquareGrowth

variable {G K : Type} [Group G] [Group K]

private theorem bounded_onto_ball_count {d : G → G → ℕ} {e : K → K → ℕ}
    (hd : wordMetricFor G d) (he : wordMetricFor K e) (f : G → K) (B n : ℕ)
    (lower : ∀ x y, d x y ≤ e (f x) (f y) + B)
    (dense : ∀ z : K, ∃ x : G, e (f x) z ≤ B) :
    #(wordBall he n) ≤ #(wordBall hd (n + 2 * B)) * #(wordBall he B) := by
  classical
  choose preimage close using dense
  let encode (z : K) : G × K :=
    let y := f 1 * z
    let x := preimage y
    (x, (f x)⁻¹ * y)
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn encode
  · intro z hz
    have zBound := (mem_wordBall he n z).mp hz
    let y := f 1 * z
    let x := preimage y
    have near : e (f x) y ≤ B := close y
    have yBound : e (f 1) y ≤ n := by
      rw [wordMetric_dist_one he (f 1) y]
      simpa [y] using zBound
    have between := wordMetricFor_triangle_nat he (f 1) y (f x)
    rw [wordMetricFor_symmetric he y (f x)] at between
    have wordDist := lower 1 x
    change (x, (f x)⁻¹ * y) ∈ wordBall hd (n + 2 * B) ×ˢ wordBall he B
    refine Finset.mem_product.mpr ⟨(mem_wordBall hd _ _).mpr ?_, ?_⟩
    · change d 1 x ≤ n + 2 * B
      omega
    · exact (mem_wordBall he _ _).mpr ((wordMetric_dist_one he (f x) y) ▸ near)
  · intro a _ b _ same
    have first := congrArg Prod.fst same
    have second := congrArg Prod.snd same
    change preimage (f 1 * a) = preimage (f 1 * b) at first
    change (f (preimage (f 1 * a)))⁻¹ * (f 1 * a) =
      (f (preimage (f 1 * b)))⁻¹ * (f 1 * b) at second
    rw [first] at second
    exact mul_left_cancel (mul_left_cancel second)

/-- No map from an infinite group to its square can satisfy the lower additive distortion
inequality and coarse surjectivity for a word metric and its sum metric. -/
theorem no_additive_distortion_to_square [Infinite G]
    {d : G → G → ℕ} (hd : wordMetricFor G d) (f : G → G × G) (B : ℕ)
    (lower : ∀ x y, d x y ≤
      d (f x).1 (f y).1 + d (f x).2 (f y).2 + B)
    (dense : ∀ z : G × G, ∃ x : G,
      d (f x).1 z.1 + d (f x).2 z.2 ≤ B) : False := by
  let squareMetric (x y : G × G) := d x.1 y.1 + d x.2 y.2
  have he : wordMetricFor (G × G) squareMetric := wordMetricFor_product_sum hd hd
  let multiplier := #(wordBall hd (2 * B)) * #(wordBall he B)
  have upper (n : ℕ) : #(wordBall he n) ≤ multiplier * #(wordBall hd n) := by
    have onto := bounded_onto_ball_count hd he f B n lower dense
    have count := Nat.mul_le_mul_right (#(wordBall he B)) (card_wordBall_add_le_mul hd n (2 * B))
    exact onto.trans (by simpa only [multiplier, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using count)
  obtain ⟨n, lowerGrowth⟩ := cutoff_ball_grows hd (2 * multiplier + 1)
  have countCutoff : #(cutoffBall hd n n) ≤ #(wordBall he n) := Finset.card_filter_le _ _
  have lowerCount := lowerGrowth n le_rfl
  have words := upper n
  have positive : 0 < #(wordBall hd n) :=
    Finset.card_pos.mpr ⟨1, (mem_wordBall hd n 1).mpr (by simpa only [wordMetricFor_self_zero hd] using Nat.zero_le n)⟩
  have := Nat.mul_le_mul_left 2 (countCutoff.trans words)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at lowerCount
  rw [← Nat.mul_assoc] at this
  omega

private def exponentMap : ThompsonF →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun b => Multiplicative.ofAdd (if b then 0 else 1)) (by
    simp only [thompsonRelations, Set.mem_insert_iff, Set.mem_singleton_iff]
    intro rel h
    rcases h with rfl | rfl <;> simp [mul_comm, mul_left_comm])

private theorem thompson_infinite : Infinite ThompsonF := by
  apply Infinite.of_surjective exponentMap
  intro z
  refine ⟨(PresentedGroup.of (rels := thompsonRelations) false) ^ z.toAdd, ?_⟩
  rw [map_zpow]
  have atGenerator : exponentMap (PresentedGroup.of (rels := thompsonRelations) false) =
      Multiplicative.ofAdd (1 : ℤ) := by simp [exponentMap]
  rw [atGenerator]
  change Multiplicative.ofAdd (z.toAdd * 1) = z
  simp

theorem thompson_no_additive_distortion_to_square
    {d : ThompsonF → ThompsonF → ℕ} (hd : wordMetricFor ThompsonF d)
    (f : ThompsonF → ThompsonF × ThompsonF) (B : ℕ)
    (lower : ∀ x y, d x y ≤ d (f x).1 (f y).1 + d (f x).2 (f y).2 + B)
    (dense : ∀ z : ThompsonF × ThompsonF, ∃ x : ThompsonF,
      d (f x).1 z.1 + d (f x).2 z.2 ≤ B) : False := by
  have : Infinite ThompsonF := thompson_infinite
  exact no_additive_distortion_to_square hd f B lower dense

end ThompsonSquareGrowth

#print axioms ThompsonSquareGrowth.no_additive_distortion_to_square
#print axioms ThompsonSquareGrowth.thompson_no_additive_distortion_to_square
