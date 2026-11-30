-- Prove2me | Theorems.hex_9e.hex_11.Thm_ProbabilityTheory_HasGaussianLaw_charFun_map_real
-- name    : ProbabilityTheory.HasGaussianLaw.charFun_map_real
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:15:02.243956+00:00
-- url     : https://prove2.me/theorems/9e1156eb-edc8-5cc0-9851-6af599e2ae68
-- title:
--   Gaussian characteristic function in terms of expectation and variance
-- statement:
--   Let $X:\Omega\to\mathbb R$ be a real random variable with Gaussian law under a measure $P$. For every real $t$, its distribution has characteristic function $$\varphi_X(t)=\exp(it\,\mathbb E_P[X]-t^2\operatorname{Var}_P(X)/2).$$ This expresses the characteristic function using the expectation and variance of the original random variable.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/Gaussian.lean#L21-L25

import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic



/-!
# Facts about Gaussian characteristic function
-/

open Complex MeasureTheory WithLp NormedSpace

open scoped Matrix NNReal Real InnerProductSpace ProbabilityTheory

open ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

theorem ProbabilityTheory.HasGaussianLaw.charFun_map_real {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℝ} (h : HasGaussianLaw X P) (t : ℝ) :
    charFun (P.map X) t = cexp (t * P[X] * I - t ^ 2 * Var[X; P] / 2) := by sorry
