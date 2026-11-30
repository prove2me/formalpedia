-- Prove2me | Theorems.hex_bc.hex_34.Thm_CoverDenseAlt_normDeg_map
-- name    : CoverDenseAlt.normDeg_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:00:03.343761+00:00
-- url     : https://prove2.me/theorems/bc345b18-3ba2-5f7c-918c-a7edc977237f
-- title:
--   Cover Dense Alt: norm Deg map
-- statement:
--   The Cover Dense Alt construction uses the norm Deg map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/NormDegreeLeOfMetricBoundedMap.lean#L40-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/NormDegreeLeOfMetricBoundedMap.lean#L40-L78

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

theorem CoverDenseAlt.normDeg_map (E E' : HermitianBundle.{0} K) (φ : E.carrier →ₗ[𝓞 K] E'.carrier) (c : ℝ)
    (hφ : Function.Injective φ) (hc : 0 < c)
    (h : ∀ (σ : K →+* ℂ) (x : Fibre σ E.carrier),
      sqAt E' σ (φ.lTensor (ComplexAt σ) x) ≤ c * sqAt E σ x) (F : Submodule (𝓞 K) E.carrier) :
    E.normDegree F ≤ E'.normDegree (F.map φ) + E.rank F / 2 * Real.log c := by sorry
