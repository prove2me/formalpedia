-- Prove2me | Theorems.hex_70.hex_e0.Thm_NullConeClock_survival_of_spectral_trials
-- name    : NullConeClock.survival_of_spectral_trials
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T21:00:31.656103+00:00
-- url     : https://prove2.me/theorems/70e07b07-b817-403b-9cee-fa30da2741f1
-- title:
--   Clock survival from approximating trials of bounded cutoff energy
-- statement:
--   Consider a family of spectral representations indexed by the focusing cutoff. At each positive $L$, the damped states converge in norm as that cutoff is removed. Suppose their limiting states converge in norm as $L\to\infty$. If trial states approach the incoming state and each trial has its own eventual uniform spectral-energy bound across cutoffs, the second limit equals the incoming state.
-- source:
--   V. Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, §5.1, Eq. (5.5) and the conditional two-limit application in Eq. (5.6) and Appendix C, Eq. (C.13). https://arxiv.org/html/2611.34924v1#S5.E6

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

theorem NullConeClock.survival_of_spectral_trials {H κ : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {F : Filter κ} [F.NeBot] {Y : κ → Type*} [∀ k, MeasurableSpace (Y k)]
    (μk : ∀ k, Measure (Y k)) (u : ∀ k, Y k → ℝ)
    (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, 0 ≤ u k x)
    (T : ∀ k, H →ₗᵢ[ℂ] Lp ℂ 2 (μk k))
    (Ω projected : H) (ψ : ℝ → H) (cut : ℝ → κ → H)
    (trial : ℕ → H) (B : ℕ → ℝ≥0)
    (damped : ∀ L, 0 < L → ∀ k, ∀ᵐ x ∂μk k,
      T k (cut L k) x = ((L / (L + u k x) : ℝ) : ℂ) * T k Ω x)
    (first : ∀ L, 0 < L → Tendsto (cut L) F (𝓝 (ψ L)))
    (second : Tendsto ψ atTop (𝓝 projected)) (approx : Tendsto trial atTop (𝓝 Ω))
    (budget : ∀ n, ∀ᶠ k in F, (∫⁻ x, ENNReal.ofReal (u k x) * ‖T k (trial n) x‖ₑ ^ 2 ∂μk k) ≤ B n) :
    projected = Ω := by sorry
