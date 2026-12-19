-- Prove2me | Theorems.hex_c4.hex_1e.Thm_PriorAgnosticAgg_RegGen_multiplier_certificate_const
-- name    : PriorAgnosticAgg.RegGen_multiplier_certificate_const
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:19:19.279272+00:00
-- url     : https://prove2.me/theorems/c41e78c8-451c-5232-95d5-708d45e9aef0
-- title:
--   Multiplier certificate: $R_{\mathrm{Gen}}(f)\le V$
-- statement:
--   **Lagrange-multiplier certificate for worst-case regret on general structures, arbitrary level.** Let $f:[0,1]^2\to[0,1]$ be a measurable aggregation function, and $R_{\mathrm{Gen}}(f)$ its worst-case regret over all information structures (Section 4.2 of the source). Suppose there are a bounded measurable function $\varphi$ on $[0,1]$ and a constant $V$ such that, for all reports $x_1,x_2\in[0,1]$,
--   $$f(x_1,x_2)^2\le V-\varphi(x_1)\,x_1-\varphi(x_2)\,x_2,$$
--   $$\bigl(1-f(x_1,x_2)\bigr)^2\le V+\varphi(x_1)(1-x_1)+\varphi(x_2)(1-x_2).$$
--   Then
--   $$R_{\mathrm{Gen}}(f)\le V .$$
--
--   The two inequalities are the pointwise conditions for the posterior $q=E[\theta\mid s_1,s_2]$ at the extreme values $q=0$ and $q=1$. The terms $\varphi(x_i)(q-x_i)$ have mean zero by the tower property, since $x_i=E[q\mid s_i]$. This generalizes the level-$\tfrac14$ certificate used for the minimax aggregators. It gives explicit upper bounds for aggregators that are not minimax, for example $\min$ and $\max$.
-- source:
--   arXiv:2604.24517v2, Lemma 2.1 (regret simplification, p. 7) and Section 4.2 (general information structures, p. 18)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_multiplier_certificate_const (f : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (C V : ℝ)
    (hf : IsAggFn f) (hfm : Measurable (Function.uncurry f)) (hφ : Measurable φ)
    (hφb : ∀ x ∈ Set.Icc (0:ℝ) 1, |φ x| ≤ C)
    (hc : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      f x₁ x₂ ^ 2 ≤ V - φ x₁ * x₁ - φ x₂ * x₂ ∧
      (1 - f x₁ x₂) ^ 2 ≤ V + φ x₁ * (1 - x₁) + φ x₂ * (1 - x₂)) :
    RegGen.{u} f ≤ ((V : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
