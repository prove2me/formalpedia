-- Prove2me | Theorems.hex_4a.hex_03.Thm_FD1D_V5_limsup_rmsSquaredCostExpectation_le
-- name    : FD1D.V5.limsup_rmsSquaredCostExpectation_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:41:38.613712+00:00
-- url     : https://prove2.me/theorems/4a038ce6-e523-5755-b744-2773d24d1f5f
-- title:
--   V5: limsup rms Squared Cost Expectation le
-- statement:
--   The V5 construction uses the limsup rms Squared Cost Expectation le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/CostBounds.lean#L358-L367
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/CostBounds.lean#L358-L367

import Definitions.hex_13.hex_0a.Def_FD1D_V5_SquaredCost
import Definitions.hex_18.hex_63.Def_FD1D_V5_Parameters
import Definitions.hex_05.hex_2d.Def_FD1D_FiniteConvergence
import Definitions.hex_66.hex_0a.Def_FD1D_V5_CostBounds
set_option autoImplicit true
open FD1D FD1D.V5
noncomputable section
open Filter
open MeasureTheory
open scoped BigOperators Topology
variable {L m : ℕ}

theorem FD1D.V5.limsup_rmsSquaredCostExpectation_le
    {m : ℕ} (hm : 1 ≤ m)
    (mu0 : FiniteLaw
      (InventoryState (DyadicNode (treeDepth m)) m)) :
    Filter.limsup (rmsSquaredCostExpectation m hm mu0) atTop ≤
      (17 / 2) * (parameterA m : ℝ) / (m : ℝ) := by sorry
