-- Prove2me | Theorems.hex_9c.hex_3f.Thm_Kyprianou_Ch10_LampertiRepair_actual_killed_increment_kernel
-- name    : Kyprianou.Ch10.LampertiRepair.actual_killed_increment_kernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:56:17.529852+00:00
-- url     : https://prove2.me/theorems/9c3f902b-1770-5c92-ae8c-37647c714dd6
-- title:
--   The genuine surviving Lévy increment kernel has its exact Laplace transform
-- statement:
--   Restrict the actual zero-start driver law to survival and push forward its coordinate. The exact killed exponent proves finiteness of every negative Laplace moment.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_killed_increment_kernel {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (ζ : Ω → Mass) (hζ : Measurable ζ)
    (T : Mechanism.Parameters) (hExp : HasKilledLaplaceExponent X ζ T) (d : Time) :
    let μ := Measure.map (X.path d) ((X.law 0).restrict {w | (d : Mass) < ζ w})
    IsFiniteMeasure μ ∧ ∀ q : Time,
      Integrable (fun z : ℝ => Real.exp (-((q : ℝ) * z))) μ ∧
      (∫⁻ z, ENNReal.ofReal (Real.exp (-((q : ℝ) * z))) ∂μ) =
        ENNReal.ofReal (Real.exp ((d : ℝ) * Mechanism.psi T q)) := by sorry
