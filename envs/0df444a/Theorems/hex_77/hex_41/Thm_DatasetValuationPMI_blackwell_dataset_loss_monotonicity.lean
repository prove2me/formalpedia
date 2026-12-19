-- Prove2me | Theorems.hex_77.hex_41.Thm_DatasetValuationPMI_blackwell_dataset_loss_monotonicity
-- name    : DatasetValuationPMI.blackwell_dataset_loss_monotonicity
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-18T16:25:48.115162+00:00
-- url     : https://prove2.me/theorems/77412412-0eaa-5067-9382-f3a1c57bd4ef
-- title:
--   Theorem A.5 — Blackwell-more-informative data lowers optimal loss
-- statement:
--   For any decision problem with a prior over states and a real-valued loss, if the second dataset's information structure is obtained by garbling the first through a Markov kernel (θ → D₁ → D₂), then the optimal expected loss using the first dataset, the infimum over measurable decision rules with defined expected loss, is at most the corresponding optimal expected loss using the second.
--   Differences from the source:
--   - generalization: the source writes minima over dataset-to-model rules without an attainment assumption → Lean uses extended-real infima over measurable decision rules whose expected loss is defined; reason: when the printed minima exist they equal these infima, so this specializes to the complete source inequality, while also covering unattained, empty (+∞) and unbounded-below (−∞) cases.
--   - generalization: the source's loss is L(h,θ) = E_{x,y∼p(x,y|θ)}[l(h(x),y)] for a data distribution p(x,y|θ) and dataset D₁ of samples → Lean allows any jointly measurable real-valued loss L(h,θ) and any information structures; reason: the source's loss and datasets are instances.
--   - encoding: the source writes the Markov chain θ → D₁ → D₂ → Lean encodes the same Blackwell comparison by a Markov kernel from D₁ to D₂ whose composition with the D₁ information kernel equals the D₂ kernel; reason: this is Definition A.3's equivalent kernel formulation.
-- source:
--   arXiv:2405.18253v4, Theorem A.5, p. 33

import Definitions.hex_7d.hex_4b.Def_DatasetValuationPMI_Blackwell

namespace DatasetValuationPMI

/-- Theorem A.5.  Optimal expected loss is encoded as an `EReal` infimum over measurable rules
with a defined expected loss, so no unattested minimizer is assumed; the loss is real-valued. -/
theorem blackwell_dataset_loss_monotonicity
    {Ω Y₁ Y₂ A : Type*} [MeasurableSpace Ω] [MeasurableSpace Y₁]
    [MeasurableSpace Y₂] [MeasurableSpace A]
    (P : DecisionProblem Ω A)
    (D₁ : InformationStructure Ω Y₁) (D₂ : InformationStructure Ω Y₂)
    (hless : BlackwellMoreInformative D₁ D₂) :
    bayesRisk P D₁ ≤ bayesRisk P D₂ := by sorry

end DatasetValuationPMI
