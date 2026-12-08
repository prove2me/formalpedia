-- Prove2me | Theorems.hex_57.hex_28.Thm_Noba2018_Periodic_bernsteinCompensatedTransform
-- name    : Noba2018.Periodic.bernsteinCompensatedTransform
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:35:52.611585+00:00
-- url     : https://prove2.me/theorems/57288b0a-d10f-522e-aa05-280e8ce63990
-- title:
--   Bernstein compensated transform
-- statement:
--   Swap the nonnegative compensated Bernstein integral and identify its rational transform.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
import Theorems.hex_38.hex_c3.Thm_Noba2018_Periodic_compensatedKernelPos
import Theorems.hex_40.hex_76.Thm_Noba2018_Periodic_realPickKernelTransform

open Noba2018.Periodic

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

/-- Tonelli for the nonnegative compensated Lévy divided difference: turns
the Bernstein mixture into an integrable rational kernel, without interchanging
separately nonintegrable truncated Lévy terms. -/

theorem Noba2018.Periodic.bernsteinCompensatedTransform (η : Measure ℝ) [SFinite η] (hη : ∀ᵐ t ∂η, 0 < t)
    (π : ℝ → ℝ) (hπ : ∀ j > 0, 0 ≤ π j)
    (hI : ∀ j > 0, Integrable (fun t : ℝ => Real.exp (-j*t)) η)
    (hRep : ∀ j > 0, π j = ∫ t, Real.exp (-j*t) ∂η)
    (a s : ℝ) (ha : 0 < a) (hs : 0 < s) (hsa : s ≠ a) :
    let K (j : ℝ) := (Real.exp (-s*j)-Real.exp (-a*j))/(s-a)+(1-Real.exp (-a*j))/a
    let ρ (t : ℝ) := s/(t*(s+t)*(a+t))
    IntegrableOn (fun j => K j*π j) (Ioi 0) →
      Integrable ρ η ∧ (∫ j in Ioi (0 : ℝ), K j*π j) = ∫ t, ρ t ∂η := by sorry
