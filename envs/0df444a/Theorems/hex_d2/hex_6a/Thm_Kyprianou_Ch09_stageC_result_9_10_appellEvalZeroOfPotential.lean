-- Prove2me | Theorems.hex_d2.hex_6a.Thm_Kyprianou_Ch09_stageC_result_9_10_appellEvalZeroOfPotential
-- name    : Kyprianou.Ch09.stageC_result_9_10_appellEvalZeroOfPotential
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T06:56:41.374023+00:00
-- url     : https://prove2.me/theorems/d26ac123-8828-5023-a0fa-4d806cc7ef6c
-- title:
--   Result 9.10, Tier-1 consumer C1: Appell evaluation at zero from the potential data
-- statement:
--   Consumer C1 of the Tier-1 build behind Theorem 9.10 of Kyprianou (2006), Chapter 9: the Tier-1 re-foundation of the Proved consumer `appellEvalZeroOfBernstein`, whose hypothesis was the dead factorial interface $hBern$. With the Tier-1 bundle in its place (Bernstein representation of $\kappa$, the identity $\mathbb{E}[e^{-\theta Y}] = a_0/\kappa(\theta)$, and the potential measure $U$ with Laplace transform $1/\kappa$), the conclusion $(Q_n)(0) \le 0$ is the sign node S at $j = n$; the bundle is projected to S's sub-bundle (the $U$ clauses are carried for wiring compatibility with the Tier-1 discharge lemma and are not used). The hypothesis $Y \ge 0$ a.e., which the dead $hBern$ smuggled in through $\rho$ on $[0,\infty)$, is explicit here.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 context; Tier-1 consumer build (nodes of DESIGN.md §6) in the WORMHOLE/MDL v1.1 reassembly of stageC_result_9_10, 2026-12-05.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_appellEvalZeroOfPotential :
  ∀ {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ)
    (n : ℕ) (Q : ℕ → Polynomial ℝ)
    (hn : 1 ≤ n)
    (hQ : B1.AppellPolynomialFamily μ Y n Q)
    (hY0 : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
    (hBern' : ∃ (a0 d0 : ℝ) (νH : Measure ℝ) (κ : ℝ → ℝ) (U : Measure ℝ),
      0 < a0 ∧ 0 ≤ d0 ∧ νH (Set.Iic 0) = 0 ∧
      IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH ∧
      (∀ θ : ℝ, 0 ≤ θ → κ θ = a0 + d0 * θ +
        ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH) ∧
      (∀ θ : ℝ, 0 ≤ θ →
        (∫ ω, Real.exp (-θ * Y ω) ∂μ) = a0 / κ θ) ∧
      U (Set.Iio 0) = 0 ∧
      (∀ θ : ℝ, 0 < θ →
        (∫ t in Set.Ici (0 : ℝ), Real.exp (-θ * t) ∂U) = 1 / κ θ)),
    (Q n).eval 0 ≤ 0 := by
  sorry

end Kyprianou.Ch09
