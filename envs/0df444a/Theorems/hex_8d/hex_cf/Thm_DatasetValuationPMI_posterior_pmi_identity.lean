-- Prove2me | Theorems.hex_8d.hex_cf.Thm_DatasetValuationPMI_posterior_pmi_identity
-- name    : DatasetValuationPMI.posterior_pmi_identity
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T18:05:28.522774+00:00
-- url     : https://prove2.me/theorems/8dcfa5ab-d084-5ac2-b36e-78b86f7afb89
-- title:
--   Theorem 4.2 (corrected: positive-support PMI identity)
-- statement:
--   For a Bayesian model of a curated dataset and test dataset that are conditionally independent given the parameter, pointwise mutual information of the observed datasets equals the logarithm of the product of their separate posterior densities divided by the product of the prior and joint-posterior densities, at every parameter value in the positive common support.
--
--   Differences from the source:
--   - correction: the source says η is an arbitrary parameter value → Lean requires η and the observed datasets to lie in the positive support of every displayed density; reason: the printed real logarithm is undefined when its denominator vanishes and can contain 0/0, while Mathlib's totalized division and Real.log zero would otherwise manufacture a value.
--   - encoding: the source starts with a curation map f and then evaluates its output → Lean takes the curated-dataset law induced by f as the dataset component of the Bayesian model; reason: Section 4 itself suppresses the auxiliary information, and this changes no mathematical instance of the identity.
-- source:
--   arXiv:2405.18253v4, Theorem 4.2, p. 9

import Definitions.hex_96.hex_ea.Def_DatasetValuationPMI_Bayesian

open MeasureTheory

namespace DatasetValuationPMI

/-- Theorem 4.2, interpreted with common-reference densities and evaluated on their positive
support so that the printed real logarithmic ratio is defined. -/
theorem posterior_pmi_identity
    {Θ D T : Type*} [MeasurableSpace Θ] [MeasurableSpace D] [MeasurableSpace T]
    {μΘ : Measure Θ} {μD : Measure D} {μT : Measure T}
    (M : BayesianDatasetModel Θ D T μΘ μD μT) (η : Θ) (d : D) (t : T)
    (hsupport : PMISupported M η d t) :
    pointwiseMutualInformation M d t = posteriorPMIScore M η d t := by sorry

end DatasetValuationPMI
