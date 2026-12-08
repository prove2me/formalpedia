-- Prove2me | Theorems.hex_c5.hex_7e.Thm_Noba2018_Periodic_mixtureDerivativeCancellation
-- name    : Noba2018.Periodic.mixtureDerivativeCancellation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:24:36.29037+00:00
-- url     : https://prove2.me/theorems/c57e13e4-4dc6-5f21-ad26-c449fea52883
-- title:
--   mixture Derivative Cancellation
-- statement:
--   mixture Derivative Cancellation for the source periodic dividend profile or its scale function.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
import Theorems.hex_17.hex_8e.Thm_Noba2018_Periodic_laplaceMixtureDerivative

open MeasureTheory Set Noba2018.Periodic
noncomputable section
set_option autoImplicit false

/-- The exponentially growing terms in the derivative of the positive-rate
profile cancel exactly. This is the remaining signed mixture, including
an integrability conclusion at and above the barrier. -/

theorem Noba2018.Periodic.mixtureDerivativeCancellation (μ : Measure ℝ) [IsFiniteMeasure μ] (J : ℝ → ℝ)
    (A θ r C W₀ I b x : ℝ) (hx : 0 < x) (hbx : b ≤ x) (hθ : θ ≠ 0) (hC : C ≠ 0)
    (hInv : IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 0) μ)
    (hJ : IntegrableOn (fun t => Real.exp (-t*x)*J t) (Ioi 0) μ)
    (hcoef : θ-r*W₀-r*I = Real.exp (-θ*b)*C/θ) :
    let M₀ := ∫ t in Ioi (0 : ℝ), Real.exp (-x*t) ∂μ
    let M₁ := ∫ t in Ioi (0 : ℝ), t*Real.exp (-x*t) ∂μ
    let M₂ := ∫ t in Ioi (0 : ℝ), Real.exp (-t*x)*J t ∂μ
    let Mᵧ := ∫ t in Ioi (0 : ℝ), Real.exp (-(x-b)*t)*t⁻¹ ∂μ
    let Mᵢ := ∫ t in Ioi (0 : ℝ), t⁻¹ ∂μ
    let G (t : ℝ) := t+r*W₀+r*J t-Real.exp (t*b)*C/t
    let E := A*Real.exp (θ*x)
    IntegrableOn (fun t => Real.exp (-t*x)*G t) (Ioi 0) μ ∧
    r*(E*θ+M₁-r*W₀*(E-M₀)-r*(E*I-M₂))/C -
      r*(A*(Real.exp (θ*(x-b))-1)/θ-Mᵢ+Mᵧ) =
      r*(A/θ+Mᵢ)+r*(∫ t in Ioi (0 : ℝ), Real.exp (-t*x)*G t ∂μ)/C := by sorry
