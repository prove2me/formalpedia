-- Prove2me | Theorems.hex_92.hex_c4.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_changeOfVariables
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_changeOfVariables
-- status  : Open
-- author  : @pageman
-- created : 2026-12-03T12:44:04.415458+00:00
-- url     : https://prove2.me/theorems/92c4b611-3e8e-55a2-8d79-41525188861d
-- title:
--   Result 9.10, Bernstein build B3: from [0,1] moments back to the Laplace representation
-- statement:
--   Node B3 of the Hausdorff route to Bernstein's representation theorem (repaired node N2'): the change of variables back. If $f$ is completely monotone on $(0,\infty)$ (guarded sense) and $\gamma$ is a measure on $[0,1]$ whose moments are $f(k+1) = \int_0^1 u^k \, \gamma(du)$ for all $k$, then there is a positive measure $\sigma$ on $[0,\infty)$ with $\sigma((-\infty,0]) = 0$ and $$f(x) = \int_0^\infty e^{-xt} \, \sigma(dt), \qquad x > 0.$$ The construction pushes $\gamma$ forward under $u = e^{-t}$ (with the finite measure $e^{-t}\sigma(dt)$ as the intermediary, whose moments are exactly $f(k+1)$); the identity then holds at every $x > 0$ because both sides are analytic in $x$ on $(1,\infty)$ and agree at $x = k+1$. Pure real analysis; no probability.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 context; WORMHOLE/MDL v1.1 R3/N3 decomposition of stageC_result_9_10_whBernsteinMoments_rep_cmDensity and of the repaired Bernstein node N2', 2026-12-03.

import Mathlib
import Definitions.hex_42.hex_7b.Def_StochasticOrders_LaplaceTransform_CompletelyMonotone
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_changeOfVariables :
  ∀ f : ℝ → ℝ, ∀ γ : Measure ℝ,
    StochasticOrders.LaplaceTransform.CompletelyMonotone f →
    γ (Set.Icc 0 1)ᶜ = 0 →
    (∀ k : ℕ, f (k + 1) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ) →
    ∃ σ : Measure ℝ, σ (Set.Iic 0) = 0 ∧
      ∀ x : ℝ, 0 < x → f x = ∫ t in Set.Ici (0 : ℝ), Real.exp (-x * t) ∂σ := by
  sorry

end Kyprianou.Ch09
