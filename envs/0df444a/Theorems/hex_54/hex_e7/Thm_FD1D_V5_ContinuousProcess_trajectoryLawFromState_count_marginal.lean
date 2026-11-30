-- Prove2me | Theorems.hex_54.hex_e7.Thm_FD1D_V5_ContinuousProcess_trajectoryLawFromState_count_marginal
-- name    : FD1D.V5.ContinuousProcess.trajectoryLawFromState_count_marginal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:00:03.084137+00:00
-- url     : https://prove2.me/theorems/54e7ab06-6a3d-5e85-b216-1e12883118ba
-- title:
--   Continuous Process: trajectory Law From State count marginal
-- statement:
--   Fixed-state trajectory counts follow the finite kernel from the matching point law.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L407-L420
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L407-L420

import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}

theorem FD1D.V5.ContinuousProcess.trajectoryLawFromState_count_marginal
    (s₀ : SpatialState m)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (fallback : Fin m) (t : ℕ) :
    Measure.map
        (fun path : ℕ → ProcessState m =>
          spatialCount L (path t).1)
        (trajectoryLawFromState (L := L) s₀ a fallback) =
      ((Dynamics.kernel
        (L := L) (m := m) a ha hm).iterate t
          (FiniteLaw.dirac (spatialCount L s₀))).toMeasure := by sorry
