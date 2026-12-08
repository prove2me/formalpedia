-- Prove2me | Theorems.hex_64.hex_15.Thm_Noba2018_Periodic_oneSignSlopeCap
-- name    : Noba2018.Periodic.oneSignSlopeCap
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:27:53.691879+00:00
-- url     : https://prove2.me/theorems/641548d2-3147-55cf-a6c0-22175cd888a3
-- title:
--   one Sign Slope Cap
-- statement:
--   one Sign Slope Cap for the source periodic dividend profile or its scale function.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

open MeasureTheory Set
noncomputable section
set_option autoImplicit false

private theorem oneSignMixtureBound (μ : Measure ℝ) (G : ℝ → ℝ) (b x a : ℝ) (hbx : b ≤ x)
    (hleft : ∀ t, 0 < t → t < a → G t ≤ 0)
    (hright : ∀ t, 0 < t → a < t → 0 ≤ G t)
    (hIb : IntegrableOn (fun t => Real.exp (-t*b)*G t) (Ioi 0) μ)
    (hIx : IntegrableOn (fun t => Real.exp (-t*x)*G t) (Ioi 0) μ) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-t*x)*G t ∂μ) ≤
      Real.exp (-a*(x-b))*(∫ t in Ioi (0 : ℝ), Real.exp (-t*b)*G t ∂μ) := by
  rw [← integral_const_mul]
  refine setIntegral_mono_on hIx (hIb.const_mul _) measurableSet_Ioi ?_
  intro t ht
  have he : Real.exp (-t*x) = Real.exp (-t*(x-b))*Real.exp (-t*b) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, mul_assoc]
  rcases lt_trichotomy t a with hlt | heq | hgt
  · have hn := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-t*b)).le (hleft t ht hlt)
    have hm : Real.exp (-a*(x-b)) ≤ Real.exp (-t*(x-b)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hlt.le) (sub_nonneg.mpr hbx))
    exact mul_le_mul_of_nonpos_right hm hn
  · rw [heq]
  · have hp := mul_nonneg (Real.exp_pos (-t*b)).le (hright t ht hgt)
    have hm : Real.exp (-t*(x-b)) ≤ Real.exp (-a*(x-b)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hgt.le) (sub_nonneg.mpr hbx))
    exact mul_le_mul_of_nonneg_right hm hp

open MeasureTheory Set
noncomputable section
set_option autoImplicit false

/-- An exponential mixture with one sign change stays below the larger
of its constant part and an earlier profile slope. The comparison can begin
arbitrarily near zero without assuming an integrable kernel at zero itself. -/

theorem Noba2018.Periodic.oneSignSlopeCap (μ : Measure ℝ) (G : ℝ → ℝ) (d : ℝ → ℝ) (r C K a b x : ℝ)
    (hr : 0 ≤ r) (hC : 0 < C) (hK : K ≤ 1) (ha : 0 ≤ a)
    (hx : 0 < x) (hbx : b ≤ x)
    (hleft : ∀ t, 0 < t → t < a → G t ≤ 0)
    (hright : ∀ t, 0 < t → a < t → 0 ≤ G t)
    (hRep : ∀ y > 0, b ≤ y → IntegrableOn (fun t => Real.exp (-t*y)*G t) (Ioi 0) μ ∧
      d y = K+r*(∫ t in Ioi (0 : ℝ), Real.exp (-t*y)*G t ∂μ)/C)
    (hOrigin : ∀ ε > 0, ∃ y, 0 < y ∧ b ≤ y ∧ y ≤ x ∧ d y ≤ 1+ε) :
    d x ≤ 1 := by sorry
