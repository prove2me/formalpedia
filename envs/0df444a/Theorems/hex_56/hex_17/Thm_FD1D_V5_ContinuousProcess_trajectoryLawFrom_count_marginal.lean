-- Prove2me | Theorems.hex_56.hex_17.Thm_FD1D_V5_ContinuousProcess_trajectoryLawFrom_count_marginal
-- name    : FD1D.V5.ContinuousProcess.trajectoryLawFrom_count_marginal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:56:57.105131+00:00
-- url     : https://prove2.me/theorems/5617210c-e0c4-5638-871e-524808fb0264
-- title:
--   Continuous Process: trajectory Law From count marginal
-- statement:
--   Every trajectory count coordinate has the corresponding finite iterate.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L171-L203
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L171-L203

import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}

theorem FD1D.V5.ContinuousProcess.trajectoryLawFrom_count_marginal
    (μ₀ : Measure (SpatialState m)) [IsProbabilityMeasure μ₀]
    (ν₀ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hμ₀ : Measure.map (spatialCount L) μ₀ = ν₀.toMeasure)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (fallback : Fin m) (t : ℕ) :
    Measure.map
        (fun path : ℕ → ProcessState m =>
          spatialCount L (path t).1)
        (trajectoryLawFrom (L := L) μ₀ a fallback) =
      ((Dynamics.kernel
        (L := L) (m := m) a ha hm).iterate t ν₀).toMeasure := by sorry
