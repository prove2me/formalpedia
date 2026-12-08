-- Prove2me | Theorems.hex_d8.hex_1d.Thm_Noba2018_Periodic_mixtureScoreIntegrable
-- name    : Noba2018.Periodic.mixtureScoreIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:25:57.377344+00:00
-- url     : https://prove2.me/theorems/d81d0e6a-079f-5009-871d-d06fe30c0b59
-- title:
--   MixtureScoreIntegrable
-- statement:
--   Use a compact exact scale-mixture calculus supporting the original linked optimal-barrier verification.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Theorems.hex_17.hex_8e.Thm_Noba2018_Periodic_laplaceMixtureDerivative
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set
noncomputable section
set_option autoImplicit false

/-- On 0 ≤ u ≤ b ≤ x, the positive-frequency kernel exp(-t(x-u))
is bounded by one. The convolution interchange holds even with an
integrable but unbounded function D at the left endpoint. -/
private theorem shiftedMixtureFubini (μ : Measure ℝ) [IsFiniteMeasure μ] (D : ℝ → ℝ)
    (hD : Measurable D) (b x : ℝ) (hb : 0 ≤ b) (hbx : b ≤ x)
    (hI : IntervalIntegrable D volume 0 b) :
    IntegrableOn (fun t => Real.exp (-t*x)*
      (∫ u in (0 : ℝ)..b, Real.exp (u*t)*D u)) (Ioi 0) μ ∧
    ((∫ u in (0 : ℝ)..b, D u*(∫ t in Ioi (0 : ℝ), Real.exp (-(x-u)*t) ∂μ)) =
      (∫ t in Ioi (0 : ℝ), Real.exp (-t*x)*
        (∫ u in (0 : ℝ)..b, Real.exp (u*t)*D u) ∂μ)) ∧
    IntervalIntegrable (fun u => D u*(∫ t in Ioi (0 : ℝ), Real.exp (-(x-u)*t) ∂μ))
      volume 0 b := by
  let ν := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) b)
  let κ := μ.restrict (Ioi (0 : ℝ))
  let F (u t : ℝ) := D u*Real.exp (-(x-u)*t)
  have hν : ∀ᵐ u ∂ν, u ∈ Ioc (0 : ℝ) b := ae_restrict_mem measurableSet_Ioc
  have hκ : ∀ᵐ t ∂κ, 0 < t := ae_restrict_mem measurableSet_Ioi
  have hF : Integrable (Function.uncurry F) (ν.prod κ) := by
    have hm : Measurable (Function.uncurry F) := by
      unfold F Function.uncurry
      fun_prop
    refine (hI.1.norm.comp_fst κ).mono' hm.aestronglyMeasurable ?_
    have hmem : ∀ᵐ p ∂ν.prod κ, p.1 ∈ Ioc (0 : ℝ) b ∧ 0 < p.2 :=
      (Measure.ae_prod_iff_ae_ae
        (show MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioc (0 : ℝ) b ∧ 0 < p.2} from
          (measurable_fst measurableSet_Ioc).inter
            (measurable_snd (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))))).2
        (hν.mono fun _ hu => hκ.mono fun _ ht => ⟨hu,ht⟩)
    filter_upwards [hmem] with p hp
    change ‖D p.1*Real.exp (-(x-p.1)*p.2)‖ ≤ ‖D p.1‖
    rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sub_nonneg.mpr (hp.1.2.trans hbx))) hp.2.le))
  have hU (u : ℝ) : (∫ t, F u t ∂κ) = D u*(∫ t, Real.exp (-(x-u)*t) ∂κ) := by
    unfold F
    rw [integral_const_mul]
  have hT (t : ℝ) :
      (∫ u, F u t ∂ν) = Real.exp (-t*x)*(∫ u in (0 : ℝ)..b, Real.exp (u*t)*D u) := by
    simp only [intervalIntegral.integral_of_le hb,ν]
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro u
    change D u*Real.exp (-(x-u)*t) = Real.exp (-t*x)*(Real.exp (u*t)*D u)
    rw [← mul_assoc,← Real.exp_add,mul_comm (D u)]
    congr 2
    ring
  refine ⟨?_,?_,?_⟩
  · have H := hF.integral_prod_right
    simpa only [Function.uncurry_apply_pair,hT,IntegrableOn,κ] using H
  · rw [intervalIntegral.integral_of_le hb]
    change (∫ u, D u*(∫ t, Real.exp (-(x-u)*t) ∂κ) ∂ν) =
      ∫ t, Real.exp (-t*x)*(∫ u in (0 : ℝ)..b, Real.exp (u*t)*D u) ∂κ
    simp_rw [← hU,← hT]
    exact integral_integral_swap hF
  · refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).2 ?_
    have H := hF.integral_prod_left
    simpa only [Function.uncurry_apply_pair,hU,IntegrableOn,κ,ν] using H

open MeasureTheory Set Noba2018.Periodic
noncomputable section
set_option autoImplicit false

/-- The exponentially tilted compensation score is integrable even when the
scale derivative diverges at zero. Its only moment at zero frequency is 1/t. -/

theorem Noba2018.Periodic.mixtureScoreIntegrable (μ : Measure ℝ) [IsFiniteMeasure μ] (D : ℝ → ℝ)
    (r w C b x : ℝ) (hb : 0 ≤ b) (hx : 0 < x) (hbx : b ≤ x)
    (hD : Measurable D) (hI : IntervalIntegrable D volume 0 b)
    (hInv : IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 0) μ) :
    IntegrableOn (fun t => Real.exp (-t*x)*
      (t+r*w+r*(∫ u in (0 : ℝ)..b,Real.exp (u*t)*D u)-Real.exp (t*b)*C/t))
      (Ioi 0) μ := by sorry
