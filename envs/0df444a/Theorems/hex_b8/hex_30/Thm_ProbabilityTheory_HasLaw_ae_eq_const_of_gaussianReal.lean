-- Prove2me | Theorems.hex_b8.hex_30.Thm_ProbabilityTheory_HasLaw_ae_eq_const_of_gaussianReal
-- name    : ProbabilityTheory.HasLaw.ae_eq_const_of_gaussianReal
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:15:04.646916+00:00
-- url     : https://prove2.me/theorems/b830703b-a7e1-5b17-919b-2c5c551fb63c
-- title:
--   Probability Theory Has Law: ae eq const of gaussian Real
-- statement:
--   The source theorem `ProbabilityTheory.HasLaw.ae_eq_const_of_gaussianReal` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/HasLaw.lean#L20-L23

import Mathlib.Probability.Distributions.Gaussian.Real



open MeasureTheory ENNReal WithLp

open ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}



variable {𝓧} {m𝓧 : MeasurableSpace 𝓧} {X : Ω → 𝓧} {μ : Measure 𝓧} {P : Measure Ω}



-- don't upstream this: it's too specific. Delete it here eventually.

theorem ProbabilityTheory.HasLaw.ae_eq_const_of_gaussianReal {X : Ω → ℝ} {μ : ℝ} (hX : HasLaw X (gaussianReal μ 0) P) :
    ∀ᵐ ω ∂P, X ω = μ := by sorry
