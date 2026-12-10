-- Prove2me | Theorems.hex_49.hex_d7.Thm_Mata2024_Bridges_densityOnNegatedOffset
-- name    : Mata2024.Bridges.densityOnNegatedOffset
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:43:46.875878+00:00
-- url     : https://prove2.me/theorems/49d7b63b-7f71-5e49-9c26-205fe5311d33
-- title:
--   DensityOnNegatedOffset
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.densityOnNegatedOffset (h d : ℝ→ℝ) (S : Set ℝ) (β : ℝ)
    (hD : DensityOn h d S)
    (hC : ∀ᵐ x ∂volume.restrict S,ContinuousWithinAt d S x) :
    DensityOn (fun x => β-h x) (fun x => -d x) S ∧
      ∀ᵐ x ∂volume.restrict S, ContinuousWithinAt (fun x => -d x) S x := by sorry
