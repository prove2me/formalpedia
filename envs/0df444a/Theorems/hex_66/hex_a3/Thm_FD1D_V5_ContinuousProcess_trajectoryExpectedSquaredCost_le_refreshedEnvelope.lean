-- Prove2me | Theorems.hex_66.hex_a3.Thm_FD1D_V5_ContinuousProcess_trajectoryExpectedSquaredCost_le_refreshedEnvelope
-- name    : FD1D.V5.ContinuousProcess.trajectoryExpectedSquaredCost_le_refreshedEnvelope
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:02:53.829126+00:00
-- url     : https://prove2.me/theorems/66a30fd1-d5b2-5814-9ba4-943e1faf547c
-- title:
--   Continuous Process: trajectory Expected Squared Cost le refreshed Envelope
-- statement:
--   The iid spatial initialization projects the concrete squared cost to the
--   refreshed finite count chain.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/TrajectoryBounds.lean#L67-L77
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/TrajectoryBounds.lean#L67-L77

import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
import Definitions.hex_66.hex_0a.Def_FD1D_V5_CostBounds
import Definitions.hex_42.hex_d4.Def_FD1D_V5_TrajectoryBounds
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.ContinuousProcess
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal ProbabilityTheory Topology
variable {L m : ℕ}

theorem FD1D.V5.ContinuousProcess.trajectoryExpectedSquaredCost_le_refreshedEnvelope
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (fallback : Fin m) (t : ℕ) :
    trajectoryExpectedSquaredCost (L := L) a hm fallback t ≤
      ((Dynamics.kernel (L := L) (m := m) a ha hm).iterate t
        (refreshedLaw L m)).expect
          (Transport.stateSquaredCostEnvelope a) := by sorry
