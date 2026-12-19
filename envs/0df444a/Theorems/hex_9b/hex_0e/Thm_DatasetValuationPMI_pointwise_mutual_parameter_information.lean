-- Prove2me | Theorems.hex_9b.hex_0e.Thm_DatasetValuationPMI_pointwise_mutual_parameter_information
-- name    : DatasetValuationPMI.pointwise_mutual_parameter_information
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T18:06:33.971763+00:00
-- url     : https://prove2.me/theorems/9b0eec19-301b-54b7-91ea-e0ece42cc682
-- title:
--   Theorem E.4 (corrected: finite-KL positive-support identities)
-- statement:
--   In the common-reference-density conditional-independence model, the posterior PMI score is the inclusion-exclusion combination PI(d)+PI(t)−PI(d∪t), which is the pointwise mutual parameter information. The same value equals PI(d)−PI(d|t) and PI(t)−PI(t|d). All three identities hold in the positive-support, finite-KL regime.
--
--   Differences from the source:
--   - correction: the source states real KL differences and Uη without finiteness or support conditions → Lean requires finite computable KL integrals and positive support for the posterior ratio; reason: this excludes undefined infinity subtraction and zero-density ratios while retaining every well-defined source instance.
--   - encoding: the source describes d∪t as the jointly observed dataset → Lean represents it by the joint posterior component of a four-posterior bundle; reason: this is exactly the belief after observing both datasets.
-- source:
--   arXiv:2405.18253v4, Theorem E.4, p. 40

import Definitions.hex_6c.hex_2c.Def_DatasetValuationPMI_ParameterInformation

open MeasureTheory

namespace DatasetValuationPMI

/-- Theorem E.4, with the inclusion--exclusion identity and both conditional-difference
identities in one statement. -/
theorem pointwise_mutual_parameter_information
    {Θ D T : Type*} [MeasurableSpace Θ] [MeasurableSpace D] [MeasurableSpace T]
    {μΘ : Measure Θ} {μD : Measure D} {μT : Measure T}
    (M : BayesianDatasetModel Θ D T μΘ μD μT) (η : Θ) (d : D) (t : T)
    (hsupport : PMISupported M η d t)
    (hprior : FiniteDensityKL (M.posteriorDT d t) M.prior)
    (hD : FiniteDensityKL (M.posteriorDT d t) (M.posteriorD d))
    (hT : FiniteDensityKL (M.posteriorDT d t) (M.posteriorT t)) :
    let B := posteriorBundle M d t
    posteriorPMIScore M η d t =
        parameterInformationD B + parameterInformationT B - parameterInformationUnion B ∧
      posteriorPMIScore M η d t = pointwiseMutualParameterInformation B ∧
      pointwiseMutualParameterInformation B =
        parameterInformationD B - conditionalParameterInformationDGivenT B ∧
      pointwiseMutualParameterInformation B =
        parameterInformationT B - conditionalParameterInformationTGivenD B := by sorry

end DatasetValuationPMI
