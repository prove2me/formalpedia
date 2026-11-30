-- Prove2me | Theorems.hex_4c.hex_7a.Thm_FD1D_V5_ContinuousProcess_trajectoryExpectedSquaredCostFromState_le_envelope
-- name    : FD1D.V5.ContinuousProcess.trajectoryExpectedSquaredCostFromState_le_envelope
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:01:11.314796+00:00
-- url     : https://prove2.me/theorems/4c7a9ecc-8f38-5ab5-8ce5-b1f08d4af979
-- title:
--   Continuous Process: trajectory Expected Squared Cost From State le envelope
-- statement:
--   Fixed-state trajectory cost is bounded by its finite-kernel iterate.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L435-L446
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L435-L446

import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}

theorem FD1D.V5.ContinuousProcess.trajectoryExpectedSquaredCostFromState_le_envelope
    (s₀ : SpatialState m)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (fallback : Fin m) (t : ℕ) :
    trajectoryExpectedSquaredCostFromState (L := L) s₀ a hm fallback t ≤
      ((Dynamics.kernel
        (L := L) (m := m) a ha hm).iterate t
          (FiniteLaw.dirac (spatialCount L s₀))).expect
        (Transport.stateSquaredCostEnvelope a) := by sorry
