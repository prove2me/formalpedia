-- Prove2me | Theorems.hex_d8.hex_ca.Thm_FD1D_finite_horizon_expected_cost_le_seven
-- name    : FD1D.finite_horizon_expected_cost_le_seven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:52:52.616173+00:00
-- url     : https://prove2.me/theorems/d8cade94-719f-54d6-8f74-a00150b1ca99
-- title:
--   FD1 D: finite horizon expected cost le seven
-- statement:
--   For `N ≥ 2m²`, at most `m` initialization cost followed by the concrete main
--   policy bound gives total expected average cost at most `7a/m`.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/FinalArithmetic.lean#L212-L289
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/FinalArithmetic.lean#L212-L289

import Definitions.hex_f0.hex_0d.Def_FD1D_Bounds
import Definitions.hex_84.hex_53.Def_FD1D_Parameters
import Definitions.hex_25.hex_1b.Def_FD1D_Arithmetic
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators

theorem FD1D.finite_horizon_expected_cost_le_seven
    {m N : ℕ} (hm : 1 ≤ m) (hN : 2 * m ^ 2 ≤ N)
    (initializationCost : ℝ)
    (cost : ℕ →
      InventoryState (DyadicNode (treeDepth m)) m → ℝ)
    (hinitialization : initializationCost ≤ (m : ℝ))
    (htransport :
      (∑ t ∈ Finset.range (N - m),
          (refreshedIterate m hm t).expect (cost t)) /
            ((N - m : ℕ) : ℝ) ≤
        1 / (leafCount m : ℝ) +
          (parameterA m : ℝ) / Real.sqrt 6 *
            Real.sqrt
              ((∑ t ∈ Finset.range (N - m),
                  (refreshedIterate m hm t).expect
                    (parameterizedHazardEnergy m)) /
                    ((N - m : ℕ) : ℝ) -
                1 / (m : ℝ) ^ 2)) :
    (initializationCost +
        ∑ t ∈ Finset.range (N - m),
          (refreshedIterate m hm t).expect (cost t)) / (N : ℝ) ≤
      7 * (parameterA m : ℝ) / (m : ℝ) := by sorry
