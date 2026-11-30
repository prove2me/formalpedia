-- Prove2me | Theorems.hex_cd.hex_1e.Thm_FD1D_V5_refreshed_average_rms_squaredCostEnvelope_le
-- name    : FD1D.V5.refreshed_average_rms_squaredCostEnvelope_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:41:11.256726+00:00
-- url     : https://prove2.me/theorems/cd1e3815-437a-45f9-81e6-cb73e261b6f3
-- title:
--   V5: refreshed average rms squared Cost Envelope le
-- statement:
--   The refreshed transient average RMS envelope is at most `8.5 a/m`.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/CostBounds.lean#L213-L323
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/CostBounds.lean#L213-L323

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

theorem FD1D.V5.refreshed_average_rms_squaredCostEnvelope_le
    {m T : ℕ} (hm : 1 ≤ m) (hT : m ^ 2 ≤ T) :
    Real.sqrt
        ((∑ t ∈ Finset.range T,
            (refreshedIterate m hm t).expect
              (parameterizedSquaredCostEnvelope m)) / (T : ℝ)) ≤
      (17 / 2) * (parameterA m : ℝ) / (m : ℝ) := by sorry
