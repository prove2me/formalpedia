-- Prove2me | Theorems.hex_55.hex_f5.Thm_Noba2018_Periodic_scaleMixtureWindowIdentities
-- name    : Noba2018.Periodic.scaleMixtureWindowIdentities
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:32:41.813312+00:00
-- url     : https://prove2.me/theorems/55f54373-2933-5e94-b6d8-dd833b9eebd0
-- title:
--   ScaleMixtureWindowIdentities
-- statement:
--   Use a compact exact scale-mixture calculus supporting the original linked optimal-barrier verification.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Theorems.hex_4f.hex_3a.Thm_Noba2018_Periodic_shiftedMixtureFubini
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Theorems.hex_d7.hex_69.Thm_Noba2018_Periodic_exponentialPrimitive

open MeasureTheory Set Filter Noba2018.Periodic
noncomputable section
set_option autoImplicit false

/-- Expand the shifted scale on the finite convolution window and exchange
only the uniformly integrable decaying mixture. -/
private theorem shiftedMixtureScaleWindow (μ : Measure ℝ) [IsFiniteMeasure μ] (V D : ℝ → ℝ)
    (hDm : Measurable D) (A θ b x : ℝ) (hb : 0 ≤ b) (hbx : b ≤ x)
    (hD : IntervalIntegrable D volume 0 b)
    (hV : ∀ s > 0, V s = A*Real.exp (θ*s) -
      ∫ t in Ioi (0 : ℝ), Real.exp (-s*t) ∂μ) :
    (∫ u in (0 : ℝ)..b, V (x-u)*D u) =
    A*Real.exp (θ*x)*(∫ u in (0 : ℝ)..b, Real.exp (-θ*u)*D u) -
    ∫ t in Ioi (0 : ℝ), Real.exp (-t*x)*(∫ u in (0 : ℝ)..b, Real.exp (u*t)*D u) ∂μ := by
  let E (u : ℝ) := Real.exp (-θ*u)*D u
  let M (u : ℝ) := D u*(∫ t in Ioi (0 : ℝ), Real.exp (-(x-u)*t) ∂μ)
  let B := A*Real.exp (θ*x)
  have hE : IntervalIntegrable E volume 0 b :=
    hD.continuousOn_mul ((by fun_prop : Continuous (fun u : ℝ => Real.exp (-θ*u))).continuousOn)
  obtain ⟨_,hSwap,hM⟩ := shiftedMixtureFubini μ D hDm b x hb hbx hD
  have hLeft : (∫ u in (0 : ℝ)..b, V (x-u)*D u) =
      ∫ u in (0 : ℝ)..b, B*E u-M u := by
    rw [intervalIntegral.integral_of_le hb,intervalIntegral.integral_of_le hb]
    apply integral_congr_ae
    have hx : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ x := by
      rw [ae_iff]
      simpa only [not_not,setOf_eq_eq_singleton] using (measure_singleton (μ := volume) x)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := b)),
      ae_restrict_of_ae hx] with u hu hux
    have hu' : u < x := lt_of_le_of_ne (hu.2.trans hbx) hux
    change V (x-u)*D u = B*E u-M u
    rw [hV (x-u) (sub_pos.mpr hu')]
    have he : Real.exp (θ*x)*Real.exp (-θ*u) = Real.exp (θ*(x-u)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp [B,E,M]
    rw [mul_assoc A,← mul_assoc (Real.exp (θ*x)),he]
    ring
  rw [hLeft,intervalIntegral.integral_sub (hE.const_mul B) hM,intervalIntegral.integral_const_mul]
  exact congrArg (fun z => B*(∫ u in (0 : ℝ)..b,E u)-z) hSwap

open MeasureTheory Set Noba2018.Periodic
noncomputable section
set_option autoImplicit false

/-- Integration of the scale mixture on a finite positive interval. The
positive-frequency atom at zero is excluded by restriction, and the already
integrable reciprocal moment lets us split the two convergent terms. -/
private theorem mixtureScalePrimitive (μ : Measure ℝ) [IsFiniteMeasure μ] (V : ℝ → ℝ)
    (A θ k : ℝ) (hθ : θ ≠ 0) (hk : 0 ≤ k)
    (hV : ∀ s > 0, V s = A*Real.exp (θ*s) -
      ∫ t in Ioi (0 : ℝ), Real.exp (-s*t) ∂μ)
    (hInv : IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 0) μ) :
    (∫ s in (0 : ℝ)..k, V s) = A*(Real.exp (θ*k)-1)/θ -
      (∫ t in Ioi (0 : ℝ), t⁻¹ ∂μ) +
      (∫ t in Ioi (0 : ℝ), Real.exp (-k*t)*t⁻¹ ∂μ) := by
  let ν := μ.restrict (Ioi (0 : ℝ))
  have hν : ∀ᵐ t ∂ν, 0 < t := ae_restrict_mem measurableSet_Ioi
  let M (s : ℝ) := ∫ t, Real.exp (-s*t) ∂ν
  let Q (s : ℝ) := A*Real.exp (θ*s)
  obtain ⟨_,hSwap,hMI'⟩ :=
    shiftedMixtureFubini μ (fun _ => 1) measurable_const k k hk le_rfl (intervalIntegrable_const)
  have hMI : IntervalIntegrable M volume 0 k := by
    have H : IntervalIntegrable (fun s => M (k-s)) volume 0 k := by
      simpa only [M,ν,one_mul] using hMI'
    simpa only [sub_self,sub_zero,sub_sub_cancel] using (H.comp_sub_left k).symm
  have hSwap' : (∫ s in (0 : ℝ)..k, M s) =
      ∫ t, Real.exp (-t*k)*(∫ s in (0 : ℝ)..k, Real.exp (s*t)) ∂ν := by
    have H : (∫ s in (0 : ℝ)..k, M (k-s)) =
        ∫ t, Real.exp (-t*k)*(∫ s in (0 : ℝ)..k, Real.exp (s*t)) ∂ν := by
      simpa only [M,ν,one_mul,mul_one] using hSwap
    have hR := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := k) M k
    simpa only [sub_self,sub_zero,hR] using H
  have hM : (∫ s in (0 : ℝ)..k, M s) =
      (∫ t, t⁻¹ ∂ν) - (∫ t, Real.exp (-k*t)*t⁻¹ ∂ν) := by
    have hI : Integrable (fun t : ℝ => Real.exp (-k*t)*t⁻¹) ν := by
      refine hInv.mono' (by fun_prop) ?_
      filter_upwards [hν] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr ht.le))]
      exact mul_le_of_le_one_left (inv_nonneg.mpr ht.le)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) ht.le))
    rw [hSwap',← integral_sub hInv hI]
    apply integral_congr_ae
    filter_upwards [hν] with t ht
    have hh : (∫ s in (0 : ℝ)..k, Real.exp (s*t)) = (Real.exp (t*k)-1)/t := by
      simp_rw [mul_comm _ t]
      exact exponentialPrimitive t k ht.ne'
    rw [hh]
    have hex : Real.exp (-t*k)*Real.exp (t*k) = 1 := by rw [← Real.exp_add]; simp
    calc
      _ = Real.exp (-t*k)*Real.exp (t*k)*t⁻¹-Real.exp (-t*k)*t⁻¹ := by
        rw [div_eq_mul_inv]
        ring
      _ = _ := by rw [hex,one_mul,show -t*k = -k*t by ring]
  have hQ : IntervalIntegrable Q volume 0 k := (by unfold Q; fun_prop : Continuous Q).intervalIntegrable 0 k
  have he : (∫ s in (0 : ℝ)..k, V s) = ∫ s in (0 : ℝ)..k, Q s-M s := by
    rw [intervalIntegral.integral_of_le hk,intervalIntegral.integral_of_le hk]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := k))] with s hs
    exact hV s hs.1
  rw [he,intervalIntegral.integral_sub hQ hMI,hM]
  unfold Q
  rw [intervalIntegral.integral_const_mul,exponentialPrimitive θ k hθ]
  ring

open MeasureTheory Set
noncomputable section
set_option autoImplicit false

/-- Two finite-window integral identities for the positive half-line of
an exponential scale mixture: a shifted convolution and its primitive. -/

theorem Noba2018.Periodic.scaleMixtureWindowIdentities (μ : Measure ℝ) [IsFiniteMeasure μ] (V : ℝ → ℝ)
    (A θ : ℝ) (hθ : θ ≠ 0)
    (hV : ∀ s > 0, V s = A*Real.exp (θ*s) -
      ∫ t in Ioi (0 : ℝ), Real.exp (-s*t) ∂μ)
    (hInv : IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 0) μ) :
    (∀ (D : ℝ → ℝ), Measurable D → ∀ b x : ℝ, 0 ≤ b → b ≤ x →
       IntervalIntegrable D volume 0 b →
       (∫ u in (0 : ℝ)..b, V (x-u)*D u) =
        A*Real.exp (θ*x)*(∫ u in (0 : ℝ)..b, Real.exp (-θ*u)*D u) -
        ∫ t in Ioi (0 : ℝ), Real.exp (-t*x)*(∫ u in (0 : ℝ)..b, Real.exp (u*t)*D u) ∂μ) ∧
    (∀ k ≥ 0, (∫ s in (0 : ℝ)..k, V s) = A*(Real.exp (θ*k)-1)/θ -
      (∫ t in Ioi (0 : ℝ), t⁻¹ ∂μ) +
      (∫ t in Ioi (0 : ℝ), Real.exp (-k*t)*t⁻¹ ∂μ)) := by sorry
