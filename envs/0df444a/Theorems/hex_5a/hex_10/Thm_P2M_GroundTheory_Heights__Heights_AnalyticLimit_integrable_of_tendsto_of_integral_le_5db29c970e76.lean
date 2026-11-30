-- Prove2me | Theorems.hex_5a.hex_10.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_integrable_of_tendsto_of_integral_le_5db29c970e76
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_integrable_of_tendsto_of_integral_le_5db29c970e76
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:06:28.972061+00:00
-- url     : https://prove2.me/theorems/5a106a80-19c3-43b9-901c-f9f8b8c237ab
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit integrable of tendsto of integral le 5db29c970e76: P2 M Ground Theory Heights  Heights Analytic Limit integrable of tendsto of integral le 5db29c970e
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit integrable of tendsto of integral le 5db29c970e76 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit integrable of tendsto of integral le 5db29c970e76 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/IntegrableOfTendstoOfIntegralLe.lean#L150-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/IntegrableOfTendstoOfIntegralLe.lean#L150-L168

import Mathlib
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_5b.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureB
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_ee.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_IntegrableOfTendstoOfIntegralLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open ReciprocityTheory.AnForm (hessC)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPsh locDens mInt MIntegrable)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_integrable_of_tendsto_of_integral_le_5db29c970e76 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {G : ℕ → α → ℝ} {F : α → ℝ} (hG : ∀ n, Integrable (G n) μ) (h0 : ∀ n, ∀ᵐ x ∂μ, 0 ≤ G n x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 (F x))) (C : ℝ)
    (hC : ∀ n, ∫ x, G n x ∂μ ≤ C) : Integrable F μ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«integrable_of_tendsto_of_integral_le» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_integrable_of_tendsto_of_integral_le_5db29c970e76
