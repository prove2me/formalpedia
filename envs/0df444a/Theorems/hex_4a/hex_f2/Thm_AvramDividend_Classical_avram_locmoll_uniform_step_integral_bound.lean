-- Prove2me | Theorems.hex_4a.hex_f2.Thm_AvramDividend_Classical_avram_locmoll_uniform_step_integral_bound
-- name    : AvramDividend.Classical.avram_locmoll_uniform_step_integral_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:23:00.176246+00:00
-- url     : https://prove2.me/theorems/4af2ec8a-ba3c-569f-98bc-5819855764e1
-- title:
--   Uniform half-open step functions have exact integrals and a uniform bound
-- statement:
--   Uniform half-open step functions have exact integrals and a uniform bound
-- source:
--   Avram stopped generator quadrature

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_uniform_step_integral_bound
    (T : ℝ≥0) (c : ℕ → ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hc : ∀ n i, |c n i| ≤ B) :
    let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0)*T/((n : ℝ≥0)+1)
    let μ : Measure ℝ := volume.restrict (Ioc 0 (T : ℝ))
    let S : ℕ → ℝ → ℝ := fun n t => ∑ i ∈ Finset.range (n+1),
      if t ∈ Ioc (u n i : ℝ) (u n (i+1) : ℝ) then c n i else 0
    (∀ n, AEStronglyMeasurable (S n) μ) ∧
      (∀ n, ∀ᵐ t ∂μ, ‖S n t‖ ≤ B) ∧
      (∀ n, (∫ t, S n t ∂μ) =
        ∑ i ∈ Finset.range (n+1), ((T : ℝ)/((n : ℝ)+1))*c n i) := by sorry
