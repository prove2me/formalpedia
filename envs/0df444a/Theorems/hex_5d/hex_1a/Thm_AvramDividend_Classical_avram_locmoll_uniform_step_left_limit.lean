-- Prove2me | Theorems.hex_5d.hex_1a.Thm_AvramDividend_Classical_avram_locmoll_uniform_step_left_limit
-- name    : AvramDividend.Classical.avram_locmoll_uniform_step_left_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:23:00.985418+00:00
-- url     : https://prove2.me/theorems/5d1a8355-ae8c-466f-b523-e649a2c7cacf
-- title:
--   Uniform stopped step functions converge to the left-limit integrand
-- statement:
--   Uniform stopped step functions converge to the left-limit integrand
-- source:
--   Avram stopped generator quadrature

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_uniform_step_left_limit
    (T θ : ℝ≥0) (hθ : θ ≤ T) (Y : ℝ≥0 → ℝ)
    (hY : ∀ t : ℝ≥0, 0 < t → Tendsto Y (𝓝[<] t) (𝓝 (Function.leftLim Y t)))
    (F : ℝ≥0 → ℝ → ℝ) (hF : Continuous (fun p : ℝ≥0 × ℝ => F p.1 p.2))
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ s < θ, |F s (Y s)| ≤ B) :
    let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0)*T/((n : ℝ≥0)+1)
    let c : ℕ → ℕ → ℝ := fun n i => if u n i < θ then F (u n i) (Y (u n i)) else 0
    let μ : Measure ℝ := volume.restrict (Ioc 0 (T : ℝ))
    let S : ℕ → ℝ → ℝ := fun n t => ∑ i ∈ Finset.range (n+1),
      if t ∈ Ioc (u n i : ℝ) (u n (i+1) : ℝ) then c n i else 0
    ∀ᵐ t ∂μ, Tendsto (fun n => S n t) atTop
      (𝓝 (if t ≤ (θ : ℝ) then F t.toNNReal (Function.leftLim Y t.toNNReal) else 0)) := by sorry
