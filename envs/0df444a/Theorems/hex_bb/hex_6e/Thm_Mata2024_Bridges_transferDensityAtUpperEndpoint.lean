-- Prove2me | Theorems.hex_bb.hex_6e.Thm_Mata2024_Bridges_transferDensityAtUpperEndpoint
-- name    : Mata2024.Bridges.transferDensityAtUpperEndpoint
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:19:57.344855+00:00
-- url     : https://prove2.me/theorems/bb6effd0-ddba-5eda-8436-95b4f066e5c8
-- title:
--   TransferDensityAtUpperEndpoint
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.transferDensityAtUpperEndpoint (f g d : ℝ→ℝ) (b : ℝ) (hb : 0<b)
    (he : EqOn f g (Ioo 0 b))
    (hf : ContinuousWithinAt f (Iio b) b) (hg : ContinuousWithinAt g (Iio b) b)
    (hD : DensityOn g d (Ioc 0 b)) (hd : ContinuousOn d (Ioc 0 b)) :
    DensityOn f d (Ioc 0 b) ∧
      ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) b), ContinuousWithinAt d (Ioc 0 b) x := by sorry
