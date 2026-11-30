-- Prove2me | Theorems.hex_8d.hex_84.Thm_FD1D_stationary_expected_cost_le_six
-- name    : FD1D.stationary_expected_cost_le_six
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:52:48.011699+00:00
-- url     : https://prove2.me/theorems/8d84e58b-4aee-53b2-8557-c7dffe31fef6
-- title:
--   FD1 D: stationary expected cost le six
-- statement:
--   For the chosen parameters, stationary equation (3) implies the advertised
--   stationary `6a/m` bound.  All hazard and parameter hypotheses are discharged
--   internally.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/FinalArithmetic.lean#L47-L104
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/FinalArithmetic.lean#L47-L104

import Definitions.hex_f0.hex_0d.Def_FD1D_Bounds
import Definitions.hex_84.hex_53.Def_FD1D_Parameters
import Definitions.hex_25.hex_1b.Def_FD1D_Arithmetic
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators

theorem FD1D.stationary_expected_cost_le_six
    {m : ℕ} (hm : 1 ≤ m)
    (μ : FiniteLaw
      (InventoryState (DyadicNode (treeDepth m)) m))
    (cost :
      InventoryState (DyadicNode (treeDepth m)) m → ℝ)
    (hμ : (parameterizedKernel m hm).IsStationary μ)
    (htransport :
      μ.expect cost ≤
        1 / (leafCount m : ℝ) +
          (parameterA m : ℝ) / Real.sqrt 6 *
            Real.sqrt
              (μ.expect (parameterizedHazardEnergy m) -
                1 / (m : ℝ) ^ 2)) :
    μ.expect cost ≤
      6 * (parameterA m : ℝ) / (m : ℝ) := by sorry
