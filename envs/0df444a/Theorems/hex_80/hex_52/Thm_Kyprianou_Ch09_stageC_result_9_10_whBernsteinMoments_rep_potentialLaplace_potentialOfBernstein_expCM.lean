-- Prove2me | Theorems.hex_80.hex_52.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_potentialOfBernstein_expCM
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_potentialOfBernstein_expCM
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-04T07:42:48.83483+00:00
-- url     : https://prove2.me/theorems/8052b195-a7ac-579d-9993-04298199f2f7
-- title:
--   _rep' grandchild P1a: exp(-s*kappa) is completely monotone on (0,infty) for each s >= 0
-- statement:
--   For each fixed $s \ge 0$, the function $\theta \mapsto e^{-s\kappa(\theta)}$ is completely monotone on $(0,\infty)$ (corpus `_v2` sense), where $\kappa$ is a Bernstein function with the displayed Lévy–Khintchine representation. Probabilistically $e^{-s\kappa(\theta)}$ is the Laplace transform of the law of the ladder-height subordinator at time $s$, a probability measure on $[0,\infty)$, and Laplace transforms of positive measures are completely monotone; analytically it is the composition of the completely monotone $e^{-s\,\cdot}$-family with the Bernstein function $\kappa$, equivalently a product/integral of elementary completely monotone factors $e^{-s d_0 \theta}$ and $e^{-s(1 - e^{-\theta x})}$ over $\nu_H$. At $s = 0$ the function is the constant $1$. This is the per-$s$ input to the $s$-integral that produces $1/\kappa$ in node P1c.
-- source:
--   Kyprianou (2006), Chapters 7 and 9 (Theorem 9.10 context); _rep' repair node in the WORMHOLE/MDL v1.1 reassembly of stageC_result_9_10_whBernsteinMoments_rep, 2026-12-04.

import Mathlib
import Definitions.hex_eb.hex_0d.Def_StochasticOrders_LaplaceTransform_CompletelyMonotone_v2
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_potentialOfBernstein_expCM :
  ∀ (a0 d0 : ℝ) (νH : Measure ℝ) (κ : ℝ → ℝ),
    0 < a0 → 0 ≤ d0 → νH (Set.Iic 0) = 0 →
    IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH →
    (∀ θ : ℝ, 0 ≤ θ → κ θ = a0 + d0 * θ +
      ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH) →
    ∀ s : ℝ, 0 ≤ s → StochasticOrders.LaplaceTransform.CompletelyMonotone (fun θ : ℝ => Real.exp (-s * κ θ)) := by
  sorry

end Kyprianou.Ch09
