-- Prove2me | Theorems.hex_9a.hex_aa.Thm_ProbabilityTheory_HasGaussianLaw_charFun_toLp_pi
-- name    : ProbabilityTheory.HasGaussianLaw.charFun_toLp_pi
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:15:14.118368+00:00
-- url     : https://prove2.me/theorems/9aaa5fb0-77d8-4801-bfae-860b29234b9e
-- title:
--   Probability Theory Has Gaussian Law: char Fun to Lp pi
-- statement:
--   The source theorem `ProbabilityTheory.HasGaussianLaw.charFun_toLp_pi` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/HasGaussianLaw.lean#L20-L36

import Definitions.hex_49.hex_b3.Def_BrownianMotion_Gaussian_CovMatrix_F000_BM8fd8dc52
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.CharacteristicFunction



open MeasureTheory ProbabilityTheory Finset WithLp Complex
open scoped NNReal

open ProbabilityTheory

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}



variable [Fintype ι]

theorem ProbabilityTheory.HasGaussianLaw.charFun_toLp_pi {X : ι → Ω → ℝ} (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P)
    (ξ : EuclideanSpace ℝ ι) :
    charFun (P.map (fun ω ↦ toLp 2 (X · ω))) ξ =
      exp (∑ i, ξ i * P[X i] * I - ∑ i, ∑ j, (ξ i : ℂ) * ξ j * (cov[X i, X j; P] / 2)) := by sorry
