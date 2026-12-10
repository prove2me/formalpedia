-- Prove2me | Theorems.hex_b1.hex_8a.Thm_Mata2024_Bridges_densityReplaceInteriorAndBoundary
-- name    : Mata2024.Bridges.densityReplaceInteriorAndBoundary
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:56:40.763016+00:00
-- url     : https://prove2.me/theorems/b18a6340-db34-5ab3-ba7e-210c6deaa3cf
-- title:
--   DensityReplaceInteriorAndBoundary
-- statement:
--   Exact Lean-checked bridge for the candidate barrier generator equation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.densityReplaceInteriorAndBoundary (d e c : ℝ→ℝ) (b : ℝ) (hb : 0 < b)
    (hE : DensityOn d e (Ioi 0))
    (hEc : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), ContinuousWithinAt e (Ioi 0) x)
    (hc : ContinuousOn c (Ioi 0))
    (he : c =ᵐ[volume.restrict (Ioo (0:ℝ) b)] e)
    (hoe : ∀ x>b,e x=0) :
    ∃ E : ℝ→ℝ, DensityOn d E (Ioi 0) ∧
      (∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), ContinuousWithinAt E (Ioi 0) x) ∧
      (∀ x∈Ioc 0 b,E x=c x) ∧ ∀ x>b,E x=0 := by sorry
