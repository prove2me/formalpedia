-- Prove2me | Theorems.hex_a6.hex_1e.Thm_HlawkaSchatten_DiagonalConstruction_hlawka_pair_symmetric_budget_14_5
-- name    : HlawkaSchatten.DiagonalConstruction.hlawka_pair_symmetric_budget_14_5
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T22:11:49.00948+00:00
-- url     : https://prove2.me/theorems/a61e6021-3db4-5c5b-a45e-91e067e6c1f5
-- title:
--   Pair-symmetric budget at p = 14/5
-- statement:
--   Let p = 14/5 and 1/(1+28/100) ≤ A < 1. For weights (A/2, A/2, (1−A)/2, (1−A)/2), there are three nonnegative coefficients of total at most one. For every real triple x a common shift h makes the weighted q-power sum of the absolute half-differences (cᵢ(x)−h)/2 at most ∑ αⱼ |xⱼ|^q, where c is the four-row Walsh map and q = p/(p−1).
-- source:
--   https://github.com/m66se/mathematical/issues/2257

import Mathlib
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic

set_option autoImplicit false

open HlawkaSchatten.DiagonalConstruction

theorem HlawkaSchatten.DiagonalConstruction.hlawka_pair_symmetric_budget_14_5 (A : ℝ)
    (hA : A ∈ Set.Ico (1/(1+28/100)) 1) :
    let q : ℝ := (14/5)/(14/5-1)
    let B := 1 - A
    let w : Fin 4 → ℝ := ![A/2, A/2, B/2, B/2]
    ∃ α : Fin 3 → ℝ, (∀ j, 0 ≤ α j) ∧ (∑ j, α j) ≤ 1 ∧
      ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
        let c : Fin 4 → ℝ := ![x 0 + x 1 + x 2, x 0 - x 1 - x 2,
          -x 0 + x 1 - x 2, -x 0 - x 1 + x 2]
        ∑ i, w i * |(c i - h)/2| ^ q ≤ ∑ j, α j * |x j| ^ q := by sorry
