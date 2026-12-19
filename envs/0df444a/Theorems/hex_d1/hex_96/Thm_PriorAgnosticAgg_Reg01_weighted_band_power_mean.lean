-- Prove2me | Theorems.hex_d1.hex_96.Thm_PriorAgnosticAgg_Reg01_weighted_band_power_mean
-- name    : PriorAgnosticAgg.Reg01_weighted_band_power_mean
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:46:53.762786+00:00
-- url     : https://prove2.me/theorems/d196e89e-f388-567e-a522-8d0424bc21cf
-- title:
--   Weighted bands and weighted power means, states $\{0,1\}$: $\mathrm{Reg}=1/4$
-- statement:
--   **Weighted bands and weighted power means with known states $\{0,1\}$.** Fix the state space to $\Theta=\{0,1\}$ and allow arbitrary (possibly correlated) information structures. Let $\mathrm{Reg}_{\{0,1\}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over this class. Every aggregator has $\mathrm{Reg}_{\{0,1\}}(f)\ge\tfrac14$, because the hard instance of Corollary 4.2 has states $\{0,1\}$.
--
--   Fix a weight $w\in[0,1]$ and write
--   $$Q_w(x)=\sqrt{w\,x_1^2+(1-w)\,x_2^2},\qquad M_{p,w}(x)=\bigl(w\,x_1^p+(1-w)\,x_2^p\bigr)^{1/p}.$$
--
--   1. Every measurable $f$ with
--   $$1-Q_w(1-x_1,1-x_2)\le f(x_1,x_2)\le M_{4,w}(x_1,x_2)\qquad\text{on }[0,1]^2$$
--   satisfies $\mathrm{Reg}_{\{0,1\}}(f)=\tfrac14$.
--   2. For every $1\le p\le4$, $\mathrm{Reg}_{\{0,1\}}(M_{p,w})=\tfrac14$.
--
--   So the weighted minimax results for general structures remain exact when the two possible states are fixed to $0$ and $1$.
--
--   **Formalization Note.** $\mathrm{Reg}_{\{0,1\}}$ is `Reg f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1)`. Lean's real power `^` with real exponent is `Real.rpow`.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4, hard instance with Theta = {0,1}

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem Reg01_weighted_band_power_mean (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (∀ f : ℝ → ℝ → ℝ, Measurable (Function.uncurry f) →
      (∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
        1 - Real.sqrt (w * (1 - x₁) ^ 2 + (1 - w) * (1 - x₂) ^ 2) ≤ f x₁ x₂ ∧
        f x₁ x₂ ≤ Real.sqrt (Real.sqrt (w * x₁ ^ 4 + (1 - w) * x₂ ^ 4))) →
      Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal)) ∧
    (∀ p : ℝ, 1 ≤ p → p ≤ 4 →
      Reg.{u} (fun x₁ x₂ => (w * x₁ ^ p + (1 - w) * x₂ ^ p) ^ (1 / p))
        (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal)) := by sorry
end PriorAgnosticAgg
