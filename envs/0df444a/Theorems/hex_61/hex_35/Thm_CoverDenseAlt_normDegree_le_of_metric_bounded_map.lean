-- Prove2me | Theorems.hex_61.hex_35.Thm_CoverDenseAlt_normDegree_le_of_metric_bounded_map
-- name    : CoverDenseAlt.normDegree_le_of_metric_bounded_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:07:44.98613+00:00
-- url     : https://prove2.me/theorems/61359038-4b3c-51bb-8db1-9c132afdaa80
-- title:
--   Cover Dense Alt: norm Degree le of metric bounded map
-- statement:
--   The Cover Dense Alt construction uses the norm Degree le of metric bounded map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/NormDegreeLeOfMetricBoundedMap.lean#L80-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/NormDegreeLeOfMetricBoundedMap.lean#L80-L98

import Definitions.hex_00.hex_eb.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SpanLeOfMem
import Definitions.hex_ad.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PNormComparison
import Definitions.hex_e5.hex_fd.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_NormDegreeLeOfMetricBoundedMap
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights NumberField TensorProduct ComplexAt GlobalTheory.CompanionTheory.Ar Matrix
open scoped BigOperators ComplexOrder
open CoverDenseAlt
variable {K : Type} [Field K] [NumberField K]

theorem CoverDenseAlt.normDegree_le_of_metric_bounded_map : ∀ (K : Type) [Field K] [NumberField K] (E E' : HermitianBundle.{0} K) (φ : E.carrier →ₗ[𝓞 K] E'.carrier) (c : ℝ), Function.Injective φ → 0 < c → (∀ (σ : K →+* ℂ) (x : Fibre σ E.carrier), sqAt E' σ (φ.lTensor (ComplexAt σ) x) ≤ c * sqAt E σ x) → (∀ F : Submodule (𝓞 K) E.carrier, E.normDegree F ≤ E'.normDegree (F.map φ) + E.rank F / 2 * Real.log c) ∧ E.slopeMax ≤ E'.slopeMax + ((Real.log c / 2 : ℝ) : EReal) := by sorry
