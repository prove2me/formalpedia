-- Prove2me | Theorems.hex_6b.hex_12.Thm_Kyprianou_Ch10_LampertiRepair_surviving_increment_measure_from_negative_laplace
-- name    : Kyprianou.Ch10.LampertiRepair.surviving_increment_measure_from_negative_laplace
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:25:18.049268+00:00
-- url     : https://prove2.me/theorems/6b124607-ee30-50ec-84ad-476fe61c07df
-- title:
--   The tested Laplace moments identify the restricted real increment law
-- statement:
--   Transfer the tested moments to the pushforward on the live event and compare with the correctly scaled candidate real measure.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.surviving_increment_measure_from_negative_laplace {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A R : Set Ω) (D : Ω → ℝ) (hD : Measurable D)
    (μ : Measure ℝ) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hμ : ∀ q > (0:ℝ), Integrable (fun x : ℝ => Real.exp (-q*x)) μ)
    (hMom : ∀ q > (0:ℝ),
      (∫⁻ w in A ∩ R, ENNReal.ofReal (Real.exp (-q * D w)) ∂P) =
        c * ∫⁻ x, ENNReal.ofReal (Real.exp (-q*x)) ∂μ) :
    Measure.map D (P.restrict (A ∩ R)) = c • μ := by sorry
