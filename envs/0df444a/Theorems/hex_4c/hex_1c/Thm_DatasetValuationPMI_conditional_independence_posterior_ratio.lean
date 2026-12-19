-- Prove2me | Theorems.hex_4c.hex_1c.Thm_DatasetValuationPMI_conditional_independence_posterior_ratio
-- name    : DatasetValuationPMI.conditional_independence_posterior_ratio
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T16:27:12.032379+00:00
-- url     : https://prove2.me/theorems/4c1cd02f-9abd-5ba9-9ed5-6f6063757fdc
-- title:
--   Lemma 4.3 (corrected: positive-support posterior ratio)
-- statement:
--   For a common-reference-density Bayesian model in which the training/curated and test datasets are conditionally independent given the parameter, the predictive-to-marginal test-density ratio equals the ratio of the two separate posterior densities to the prior and joint-posterior densities at every parameter and dataset triple on which all displayed real ratios are positive and defined.
--
--   Differences from the source:
--   - correction: the source states the real ratio for every parameter and observation value → Lean restricts evaluation to positive prior, posterior, marginal, joint, and predictive density values; reason: at zero-density values the printed expression contains division by zero or 0/0 and density versions are not pointwise canonical.
--   - encoding: the source uses p(·) for both masses and continuous densities → Lean uses densities relative to named common reference measures; reason: counting measures recover mass functions while continuous reference measures recover the intended density formulation.
-- source:
--   arXiv:2405.18253v4, Lemma 4.3, p. 9

import Definitions.hex_96.hex_ea.Def_DatasetValuationPMI_Bayesian

open MeasureTheory

namespace DatasetValuationPMI

/-- Lemma 4.3, with the common-reference density and positive-support convention explicit. -/
theorem conditional_independence_posterior_ratio
    {Θ D T : Type*} [MeasurableSpace Θ] [MeasurableSpace D] [MeasurableSpace T]
    {μΘ : Measure Θ} {μD : Measure D} {μT : Measure T}
    (M : BayesianDatasetModel Θ D T μΘ μD μT) (η : Θ) (d : D) (t : T)
    (hsupport : PMISupported M η d t) :
    M.conditionalTGivenD d t / M.marginalT t =
      (M.posteriorD d η * M.posteriorT t η) /
        (M.prior η * M.posteriorDT d t η) := by sorry

end DatasetValuationPMI
