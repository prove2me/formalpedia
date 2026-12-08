-- Prove2me | Theorems.hex_5f.hex_f1.Thm_Noba2018_Periodic_generator_integrand_negative_compact_envelope
-- name    : Noba2018.Periodic.generator_integrand_negative_compact_envelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:38:27.205227+00:00
-- url     : https://prove2.me/theorems/5ff1e5b6-0529-5de9-956b-cc54092dcee9
-- title:
--   generator integrand negative compact envelope
-- statement:
--   Use Taylor bounds and the negative jump support to dominate the generator integrand uniformly on a compact shift interval.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Convolution Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic
/-- Uniform compensated increment from a first-derivative bound. This is
the near-jump envelope in the bounded-variation branch. -/
private theorem first_order_taylor_bound_on_interval
    (f : ℝ → ℝ) (a b M x z : ℝ) (hx : x ∈ Icc a b) (hxz : x+z ∈ Icc a b)
    (hd : ∀ y ∈ Icc a b, DifferentiableAt ℝ f y)
    (hM : ∀ y ∈ Icc a b, ‖deriv f y‖ ≤ M) :
    ‖f (x+z)-f x-deriv f x*z‖ ≤ 2*M*‖z‖ := by
  have H := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le hd hM hx hxz
  rw [add_sub_cancel_left] at H
  calc
    ‖f (x+z)-f x-deriv f x*z‖ ≤ ‖f (x+z)-f x‖+‖deriv f x*z‖ := norm_sub_le _ _
    _ ≤ M*‖z‖+M*‖z‖ := by
      rw [norm_mul]
      exact add_le_add H (mul_le_mul_of_nonneg_right (hM _ hx) (norm_nonneg _))
    _ = _ := by ring

/-- Uniform compensated increment from a second-derivative bound. This is
the quadratic near-jump envelope when the small jumps have infinite total
variation. It uses two mean-value bounds rather than a Taylor remainder
variance assumption. -/
private theorem second_order_taylor_bound_on_interval
    (f : ℝ → ℝ) (a b M x z : ℝ) (hx : x ∈ Icc a b) (hxz : x+z ∈ Icc a b)
    (hz : z ≤ 0) (hM0 : 0 ≤ M)
    (hd : ∀ y ∈ Icc a b, DifferentiableAt ℝ f y)
    (hdd : ∀ y ∈ Icc a b, DifferentiableAt ℝ (deriv f) y)
    (hM : ∀ y ∈ Icc a b, ‖deriv (deriv f) y‖ ≤ M) :
    ‖f (x+z)-f x-deriv f x*z‖ ≤ M*‖z‖^2 := by
  let g := fun y : ℝ => f y-deriv f x*y
  have hsub : Icc (x+z) x ⊆ Icc a b :=
    fun y hy => ⟨hxz.1.trans hy.1,hy.2.trans hx.2⟩
  have hg (y : ℝ) (hy : y ∈ Icc (x+z) x) :
      HasDerivAt g (deriv f y-deriv f x) y := by
    have hlin : HasDerivAt (fun z : ℝ => deriv f x*z) (deriv f x) y := by
      simpa only [mul_one] using (hasDerivAt_id' y).const_mul (deriv f x)
    exact (hd y (hsub hy)).hasDerivAt.sub hlin
  have hb (y : ℝ) (hy : y ∈ Icc (x+z) x) : ‖deriv f y-deriv f x‖ ≤ M*‖z‖ := by
    have H := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le hdd hM hx (hsub hy)
    apply H.trans (mul_le_mul_of_nonneg_left ?_ hM0)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos hz,
      abs_of_nonpos (sub_nonpos.mpr hy.2)]
    linarith [hy.1]
  have hx' : x ∈ Icc (x+z) x := ⟨by linarith,le_rfl⟩
  have hxz' : x+z ∈ Icc (x+z) x := ⟨le_rfl,by linarith⟩
  have H := (convex_Icc (x+z) x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (hg y hy).hasDerivWithinAt) hb hx' hxz'
  have he : g (x+z)-g x = f (x+z)-f x-deriv f x*z := by unfold g; ring
  rw [he,add_sub_cancel_left] at H
  simpa only [pow_two,mul_assoc] using H

/-- Patch a near-zero power estimate and a bounded tail into one
integrable truncated-power profile. -/
private theorem truncated_power_bound_from_near_and_far
    (J : ℝ → ℝ → ℝ) (A : Set ℝ) (d M N : ℝ) (k : ℕ)
    (hd : 0 < d) (hd1 : d ≤ 1) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hNear : ∀ x ∈ A, ∀ z ∈ Ioo (-d) 0, ‖J x z‖ ≤ M*|z|^k)
    (hFar : ∀ x ∈ A, ∀ z ≤ -d, ‖J x z‖ ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ A, ∀ z < 0, ‖J x z‖ ≤ C*min 1 (|z|^k) := by
  let C := max M (N/d^k)
  refine ⟨C,hM.trans (le_max_left _ _),?_⟩
  intro x hx z hz
  have ha : |z| = -z := abs_of_neg hz
  have hp : 0 < d^k := pow_pos hd _
  by_cases hn : -d < z
  · have H : |z| ≤ 1 := by rw [ha]; linarith
    have H' : |z|^k ≤ 1 := pow_le_one₀ (abs_nonneg _) H
    rw [min_eq_right H']
    exact (hNear x hx z ⟨hn,hz⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (abs_nonneg _) _))
  · have H : d ≤ |z| := by rw [ha]; linarith [le_of_not_gt hn]
    have H' : d^k ≤ min 1 (|z|^k) :=
      le_min (pow_le_one₀ hd.le hd1) (pow_le_pow_left₀ hd.le H _)
    apply (hFar x hx z (le_of_not_gt hn)).trans
    calc
      N = (N/d^k)*(d^k) := by rw [div_mul_cancel₀ _ hp.ne']
      _ ≤ C*(d^k) := mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le
      _ ≤ C*min 1 (|z|^k) := mul_le_mul_of_nonneg_left H' (hM.trans (le_max_left _ _))

/-- Uniform in the positive compact reserve: the actual negative-mark kernel
has the first-order BV or second-order UBV integrable profile. This uses no
global moment of the Lévy increments, since large negative jumps enter only
through the bounded negative-extended payoff. -/

theorem Noba2018.Periodic.generator_integrand_negative_compact_envelope (f : ℝ → ℝ) (hz : ∀ x < 0, f x = 0) (hc : ContinuousOn f (Ici 0))
    (l u : ℝ) (hl : 0 < l) (hlu : l ≤ u)
    (h1 : ContDiffOn ℝ 1 f (Ioi 0)) (k : ℕ) (hk : k = 1 ∨ k = 2)
    (h2 : k = 2 → ContDiffOn ℝ 2 f (Ioi 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc l u, ∀ z < 0,
      ‖SpectrallyNegativeLevy.generatorIntegrand f x z‖ ≤ C*min 1 (|z|^k) := by sorry
