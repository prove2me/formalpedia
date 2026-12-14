-- Prove2me | Theorems.hex_52.hex_8c.Thm_GeneralQPA_lemma_S5_12
-- name    : GeneralQPA.lemma_S5_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:11.723552+00:00
-- url     : https://prove2.me/theorems/528c125b-02e7-506d-900d-d1d0980f8219
-- title:
--   Lemma S5.12 — mediant-type equivalences for ratios
-- statement:
--   Let $0<A<B$ and $a,b\in\mathbb R$. Then
--
--   $$\frac aA\le\frac bB\iff\frac aA\le\frac{b-a}{B-A}\iff\frac bB\le\frac{b-a}{B-A},$$
--
--   and the same equivalences hold with all inequalities reversed. The lemma compares averages over nested sets in the monotonicity proofs.
--
--   Differences from the source: none.
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S5.12, p. 44 (PDF 60)

import Mathlib
import Definitions.hex_e6.hex_4f.Def_GeneralQPA_Diagrams

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S5.12 (Relative difference inequalities), PDF 60. For `0 < A < B` and `a, b ∈ ℝ`:
`a/A ≤ b/B ⇔ a/A ≤ (b − a)/(B − A) ⇔ b/B ≤ (b − a)/(B − A)`, and the same for the reversed
inequalities (Eq. (S296)). -/
theorem lemma_S5_12 (A B a b : ℝ) (hA : 0 < A) (hAB : A < B) :
    ((a / A ≤ b / B ↔ a / A ≤ (b - a) / (B - A)) ∧
      (a / A ≤ (b - a) / (B - A) ↔ b / B ≤ (b - a) / (B - A))) ∧
    ((b / B ≤ a / A ↔ (b - a) / (B - A) ≤ a / A) ∧
      ((b - a) / (B - A) ≤ a / A ↔ (b - a) / (B - A) ≤ b / B)) := by sorry

end GeneralQPA
