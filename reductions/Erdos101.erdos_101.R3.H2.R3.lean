import OMAReductions.R_Erdos101_erdos_101_R3

-- Reduction Erdos101.erdos_101.R3.H2.R3 of Erdos101.erdos_101.R3.H2
-- Credit: @SlipstreamAI

/-!
# Erdos 101: linear-minimum-degree four-point line core extraction for anchor-generated sets

To show that a large anchor-generated configuration `(T, B)` cannot contain at least
`|T| ^ 2 / s` four-point lines (`OMA.R_Erdos101_erdos_101_R3.H2`), we factor out the
combinatorial core-extraction step from the geometric sparsity problem:

* `H1` (iterative minimum-degree core extraction): every dense four-point line configuration `T`
  with `|T| ^ 2 ≤ s * |L_4(T)|` contains a linear-size subconfiguration `U ⊆ T`
  (`|T| ≤ 2 * s * |U|`) and a family `L ⊆ L_4(U)` of at least `|T| ^ 2 / (2 * s)` four-point
  lines in `U` such that every point of `U` is incident to at least `|T| / (2 * s)` lines in `L`.
* `H2` (open geometric core): no sufficiently large anchor-generated configuration `(T, B)` with
  `|B| ^ 2 ≤ C * |T|` admits such a linear-size, linear-minimum-degree four-point line core.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3

open EuclideanGeometry
open scoped Classical

/-- Combinatorial core extraction: every dense four-point line set contains a linear-size core
`U` and a dense family `L` of four-point lines in `U` with linear minimum point degree. -/
def H1 : Prop :=
  ∀ s : ℕ, 0 < s → ∀ T : Finset ℝ², 0 < T.card →
    NonCollinearFor 5 (T : Set ℝ²) →
    T.card ^ 2 ≤ s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard →
    ∃ (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
      U ⊆ T ∧ T.card ≤ 2 * s * U.card ∧ T.card ^ 2 ≤ 2 * s * L.card ∧
      (∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²)) ∧
      (∀ p ∈ U, T.card ≤ 2 * s * (L.filter (p ∈ ·)).card)

/-- Open geometric core: sufficiently large anchor-generated configurations with at most
`sqrt(C * |T|)` anchors admit no linear-size, linear-minimum-degree four-point line core. -/
def H2 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    ¬ ∃ (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
      U ⊆ T ∧ T.card ≤ 2 * s * U.card ∧ T.card ^ 2 ≤ 2 * s * L.card ∧
      (∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²)) ∧
      (∀ p ∈ U, T.card ≤ 2 * s * (L.filter (p ∈ ·)).card)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3.H2 := by
  intro hCore hSparse s C hs
  obtain ⟨N, hN⟩ := hSparse s C hs
  refine ⟨max N 1, fun T B hT hnc hBT hB hgen => ?_⟩
  by_contra hdense
  push Not at hdense
  have hTpos : 0 < T.card := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hT)
  have hTN : N ≤ T.card := (le_max_left N 1).trans hT
  exact hN T B hTN hnc hBT hB hgen (hCore s hs T hTpos hnc hdense)

end OMA.R_Erdos101_erdos_101_R3_H2_R3
