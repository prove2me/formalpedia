-- Prove2me | Theorems.hex_d1.hex_bf.Thm_positiveDilationHomogeneityGivesPowerIntensityDensityV1
-- name    : positiveDilationHomogeneityGivesPowerIntensityDensityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T21:55:45.209863+00:00
-- url     : https://prove2.me/theorems/d1bf7d46-6f9d-5031-be0e-058505752449
-- title:
--   Positive intensity density of a homogeneous Lévy measure
-- statement:
--   A measure homogeneous under all positive spatial dilations, with finite positive tails and positive mass on the positive half-line, has strictly positive power-law density Cz^(-α-1) there. Compute strict tails and compare the resulting measures by their tails.
-- source:
--   Doney and Kyprianou (2006), Example 7; Kyprianou (2006), Exercise 7.4(iv).

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem positiveDilationHomogeneityGivesPowerIntensityDensityV1
    (Pi : Measure ℝ) (α : ℝ) (hα : 0 < α)
    (hFinite : ∀ v : ℝ, 0 < v → Pi (Ioi v) < ⊤)
    (hPositive : 0 < Pi (Ioi 0))
    (hScale : ∀ r : ℝ, 0 < r →
      Measure.map (fun z : ℝ => r*z) Pi = ENNReal.ofReal (r^α) • Pi) :
    ∃ C : ℝ, 0 < C ∧ Pi.restrict (Ioi 0) =
      (volume.restrict (Ioi (0:ℝ))).withDensity (fun z : ℝ =>
        ENNReal.ofReal (C*z^(-α-1))) := by sorry
