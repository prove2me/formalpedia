-- Prove2me | Theorems.hex_66.hex_77.Thm_FD1D_finite_horizon_expected_cost_le_seven_after_refresh
-- name    : FD1D.finite_horizon_expected_cost_le_seven_after_refresh
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:03:13.914802+00:00
-- url     : https://prove2.me/theorems/66775b3b-e1ae-526c-a556-f274eda2c355
-- title:
--   FD1 D: finite horizon expected cost le seven after refresh
-- statement:
--   The final finite-horizon wrapper.  Its first conclusion identifies the
--   explicit schedule's terminal count law with `refreshedLaw`; its second
--   conclusion invokes the main arithmetic theorem with the initialization bound
--   proved above, so neither fact remains a hypothesis.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L323-L354
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L323-L354

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators

theorem FD1D.finite_horizon_expected_cost_le_seven_after_refresh
    {m N : ℕ} (hm : 1 ≤ m) (hN : 2 * m ^ 2 ≤ N)
    (initial : RefreshSupply (treeDepth m) m)
    (R : ReplenishmentCoordinates (treeDepth m) m)
    (demand : Fin m → ℝ)
    (hdemand : ∀ j, demand j ∈ Set.Icc (0 : ℝ) 1)
    (cost : ℕ →
      InventoryState (DyadicNode (treeDepth m)) m → ℝ)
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
    refreshCountLaw initial R m =
        refreshedLaw (treeDepth m) m ∧
      (initializationMatchingCost initial demand +
          ∑ t ∈ Finset.range (N - m),
            (refreshedIterate m hm t).expect (cost t)) / (N : ℝ) ≤
        7 * (parameterA m : ℝ) / (m : ℝ) := by sorry
