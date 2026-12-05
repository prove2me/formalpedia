-- Prove2me | Theorems.hex_6c.hex_e9.Thm_Kyprianou_Ch09_stageC_result_9_10_bernstein_deriv
-- name    : Kyprianou.Ch09.stageC_result_9_10_bernstein_deriv
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T06:57:25.986746+00:00
-- url     : https://prove2.me/theorems/6ce99f00-0ee9-5a26-a0fd-086feb70d018
-- title:
--   Result 9.10, Tier-1 build L1: derivatives of a Bernstein function from its Lévy–Khintchine representation
-- statement:
--   Pure-analysis node L1 of the Tier-1 consumer build behind Theorem 9.10 of Kyprianou (2006), Chapter 9. A Bernstein function given in Lévy–Khintchine form $\kappa(\theta) = a_0 + d_0\theta + \int_{(0,\infty)} (1 - e^{-\theta x})\,\nu_H(dx)$ with $\int (1\wedge x)\,\nu_H(dx) < \infty$ is smooth on $(0,\infty)$, with $\kappa'(\theta) = d_0 + \int x e^{-\theta x}\,\nu_H(dx)$ and $\kappa^{(k)}(\theta) = (-1)^{k+1} \int x^k e^{-\theta x}\,\nu_H(dx)$ for $k \ge 2$, by differentiation under the integral sign with dominator $C_{k,\theta_0}(1\wedge x)$ on $\theta \ge \theta_0 > 0$. In particular $(-1)^k \kappa^{(k)}(\theta) \le 0$ for all $k \ge 1$, the sign input of the Tier-1 sign node.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 context; Tier-1 consumer build (nodes of DESIGN.md §6) in the WORMHOLE/MDL v1.1 reassembly of stageC_result_9_10, 2026-12-05.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_bernstein_deriv :
  ∀ (a0 d0 : ℝ) (νH : Measure ℝ) (κ : ℝ → ℝ)
    (hνH0 : νH (Set.Iic 0) = 0)
    (hνHint : IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH)
    (hκrep : ∀ θ : ℝ, 0 ≤ θ → κ θ = a0 + d0 * θ +
      ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH),
    ContDiffOn ℝ (⊤ : ℕ∞) κ (Set.Ioi 0) ∧
    (∀ θ : ℝ, 0 < θ →
      deriv κ θ = d0 + ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-θ * x) ∂νH) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ θ : ℝ, 0 < θ →
      iteratedDeriv k κ θ =
        (-1 : ℝ) ^ (k + 1) * ∫ x in Set.Ioi (0 : ℝ), x ^ k * Real.exp (-θ * x) ∂νH) := by
  sorry

end Kyprianou.Ch09
