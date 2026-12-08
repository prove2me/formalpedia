-- Prove2me | Theorems.hex_c5.hex_28.Thm_Noba2018_Periodic_bernsteinDensitySigmaFinite
-- name    : Noba2018.Periodic.bernsteinDensitySigmaFinite
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:40:51.0958+00:00
-- url     : https://prove2.me/theorems/c5282ce8-be67-564a-b5a0-718e7b7fef67
-- title:
--   Bernstein density sigma finite
-- statement:
--   Use the positive real frequency representation to obtain the sigma-finite mixing measure required by the integral identities.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.bernsteinDensitySigmaFinite (μ : Measure ℝ) (h0 : μ (Iio 0) = 0)
    (hI : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ici 0) μ) : SigmaFinite μ := by sorry
