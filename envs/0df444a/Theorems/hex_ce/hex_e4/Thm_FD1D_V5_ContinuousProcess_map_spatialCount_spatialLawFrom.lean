-- Prove2me | Theorems.hex_ce.hex_e4.Thm_FD1D_V5_ContinuousProcess_map_spatialCount_spatialLawFrom
-- name    : FD1D.V5.ContinuousProcess.map_spatialCount_spatialLawFrom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:35:36.568396+00:00
-- url     : https://prove2.me/theorems/cee44ba0-aec8-4074-9747-a9d74b92e16b
-- title:
--   Continuous Process: map spatial Count spatial Law From
-- statement:
--   If `μ₀` projects to the finite count law `ν₀`, every later spatial marginal
--   projects to the corresponding iterate of the finite count kernel.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L64-L84
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L64-L84

import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}

theorem FD1D.V5.ContinuousProcess.map_spatialCount_spatialLawFrom
    (μ₀ : Measure (SpatialState m)) [IsProbabilityMeasure μ₀]
    (ν₀ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hμ₀ : Measure.map (spatialCount L) μ₀ = ν₀.toMeasure)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (fallback : Fin m) (t : ℕ) :
    Measure.map (spatialCount L)
        (spatialLawFrom (L := L) μ₀ a fallback t) =
      ((Dynamics.kernel
        (L := L) (m := m) a ha hm).iterate t ν₀).toMeasure := by sorry
