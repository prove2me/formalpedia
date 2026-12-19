-- Prove2me | Theorems.hex_ae.hex_64.Thm_DatasetValuationPMI_pmi_kl_decomposition
-- name    : DatasetValuationPMI.pmi_kl_decomposition
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T16:33:55.693086+00:00
-- url     : https://prove2.me/theorems/ae64c07b-2da3-5d73-a74b-60d1b8f2e8bd
-- title:
--   Lemma E.5 (corrected: finite-KL positive-support decomposition)
-- statement:
--   In the common-reference-density conditional-independence model, at a positive-support parameter value, the posterior PMI score equals KL from the joint posterior to the prior minus KL from the joint posterior to each separate posterior, provided all three real KL integrals are finite and computable.
--
--   Differences from the source:
--   - correction: the source subtracts three real KL expressions without finiteness or support conditions → Lean requires the three density KL integrands to be integrable, their denominators positive wherever the joint posterior is positive, and the PMI evaluation point to have positive support; reason: otherwise the printed real subtraction or posterior ratio may be undefined.
--   - encoding: the source writes KL between posterior distributions → Lean integrates their common-reference densities; reason: this is the same KL value in the finite absolutely continuous regime used by the paper's calculation.
-- source:
--   arXiv:2405.18253v4, Lemma E.5, p. 41

import Definitions.hex_6c.hex_2c.Def_DatasetValuationPMI_ParameterInformation

open MeasureTheory

namespace DatasetValuationPMI

/-- Lemma E.5, in the finite-KL regime required by its real-valued subtraction. -/
theorem pmi_kl_decomposition
    {Θ D T : Type*} [MeasurableSpace Θ] [MeasurableSpace D] [MeasurableSpace T]
    {μΘ : Measure Θ} {μD : Measure D} {μT : Measure T}
    (M : BayesianDatasetModel Θ D T μΘ μD μT) (η : Θ) (d : D) (t : T)
    (hsupport : PMISupported M η d t)
    (hprior : FiniteDensityKL (M.posteriorDT d t) M.prior)
    (hD : FiniteDensityKL (M.posteriorDT d t) (M.posteriorD d))
    (hT : FiniteDensityKL (M.posteriorDT d t) (M.posteriorT t)) :
    posteriorPMIScore M η d t =
      densityKL (M.posteriorDT d t) M.prior -
      densityKL (M.posteriorDT d t) (M.posteriorD d) -
      densityKL (M.posteriorDT d t) (M.posteriorT t) := by sorry

end DatasetValuationPMI
