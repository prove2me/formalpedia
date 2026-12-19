-- Prove2me | Theorems.hex_5e.hex_71.Thm_PriorAgnosticAgg_RegGen_multiplier_certificate_two
-- name    : PriorAgnosticAgg.RegGen_multiplier_certificate_two
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:36:29.244866+00:00
-- url     : https://prove2.me/theorems/5e71ebbe-d7ce-5ee0-b70a-41f739f5d189
-- title:
--   Two-multiplier certificate: $R_{\mathrm{Gen}}(f)\le V$
-- statement:
--   **Two-multiplier certificate for upper bounds on the general regret.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret over all binary-state information structures (Section 4.2). Let $f$ be a measurable aggregation function, let $\varphi,\psi$ be measurable functions bounded on $[0,1]$, and let $V\in\mathbb R$. Suppose that for all $x_1,x_2\in[0,1]$:
--
--   1. (state $0$) $f(x_1,x_2)^2\le V-\varphi(x_1)\,x_1-\psi(x_2)\,x_2$;
--   2. (state $1$) $\bigl(1-f(x_1,x_2)\bigr)^2\le V+\varphi(x_1)(1-x_1)+\psi(x_2)(1-x_2)$.
--
--   Then
--   $$R_{\mathrm{Gen}}(f)\le V .$$
--
--   This extends the single-multiplier certificate $\varphi=\psi$ to aggregators that treat the two experts differently, such as weighted means. One multiplier is attached to each expert's report. For example, the weighted pool $wx_1+(1-w)x_2$ is certified with $V=\tfrac14$, $\varphi=-2w(x-\tfrac12)$ and $\psi=-2(1-w)(x-\tfrac12)$.
-- source:
--   arXiv:2604.24517v2, Lemma 2.1 and Section 4.2 / Corollary 4.2 (p. 18-19): general information structures

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_multiplier_certificate_two (f : ℝ → ℝ → ℝ) (φ ψ : ℝ → ℝ) (C V : ℝ)
    (hf : IsAggFn f) (hfm : Measurable (Function.uncurry f)) (hφ : Measurable φ) (hψ : Measurable ψ)
    (hφb : ∀ x ∈ Set.Icc (0:ℝ) 1, |φ x| ≤ C) (hψb : ∀ x ∈ Set.Icc (0:ℝ) 1, |ψ x| ≤ C)
    (hc : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      f x₁ x₂ ^ 2 ≤ V - φ x₁ * x₁ - ψ x₂ * x₂ ∧
      (1 - f x₁ x₂) ^ 2 ≤ V + φ x₁ * (1 - x₁) + ψ x₂ * (1 - x₂)) :
    RegGen.{u} f ≤ ((V : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
