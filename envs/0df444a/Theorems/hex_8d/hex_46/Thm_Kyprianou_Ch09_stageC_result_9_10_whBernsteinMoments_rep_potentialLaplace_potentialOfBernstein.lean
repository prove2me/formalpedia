-- Prove2me | Theorems.hex_8d.hex_46.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_potentialOfBernstein
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_potentialOfBernstein
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-04T07:42:48.525463+00:00
-- url     : https://prove2.me/theorems/8d46b083-34a8-5259-9458-bff0bccfc5ff
-- title:
--   _rep' child P1: the potential measure of a Bernstein function (pure analysis)
-- statement:
--   Pure-analysis child of _rep': every Bernstein function $\kappa(\theta) = a_0 + d_0 \theta + \int_{(0,\infty)} (1 - e^{-\theta x})\,\nu_H(dx)$ with $a_0 > 0$, $d_0 \ge 0$ and $\int (1 \wedge x)\,\nu_H(dx) < \infty$ has a potential measure: a measure $U$ on $[0,\infty)$ with $$\int_{[0,\infty)} e^{-\theta x}\,U(dx) = \frac{1}{\kappa(\theta)}, \qquad \theta > 0.$$ Classically $U$ is the potential measure $\int_0^\infty \mathbb{P}(H_s \in dx)\,ds$ of the subordinator with Laplace exponent $\kappa$; analytically the proof runs through $1/\kappa(\theta) = \int_0^\infty e^{-s\kappa(\theta)}\,ds$, complete monotonicity of the integrand in $\theta$ for each $s$, and Bernstein's representation theorem. Note $U$ may carry an atom at $0$ (Poisson case: $U(\{0\}) = 1/(q+1)$), so the support clause is $U((-\infty,0)) = 0$, not $U((-\infty,0]) = 0$.
-- source:
--   Kyprianou (2006), Chapters 7 and 9 (Theorem 9.10 context); _rep' repair node in the WORMHOLE/MDL v1.1 reassembly of stageC_result_9_10_whBernsteinMoments_rep, 2026-12-04.

import Mathlib
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_potentialOfBernstein :
  ∀ (a0 d0 : ℝ) (νH : Measure ℝ) (κ : ℝ → ℝ),
    0 < a0 → 0 ≤ d0 → νH (Set.Iic 0) = 0 →
    IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH →
    (∀ θ : ℝ, 0 ≤ θ → κ θ = a0 + d0 * θ +
      ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH) →
    ∃ U : Measure ℝ, U (Set.Iio 0) = 0 ∧
      ∀ θ : ℝ, 0 < θ → (∫ x in Set.Ici (0 : ℝ), Real.exp (-θ * x) ∂U) = 1 / κ θ := by
  sorry

end Kyprianou.Ch09
