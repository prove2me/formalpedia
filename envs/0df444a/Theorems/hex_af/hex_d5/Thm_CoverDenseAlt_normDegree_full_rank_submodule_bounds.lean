-- Prove2me | Theorems.hex_af.hex_d5.Thm_CoverDenseAlt_normDegree_full_rank_submodule_bounds
-- name    : CoverDenseAlt.normDegree_full_rank_submodule_bounds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:29:47.647812+00:00
-- url     : https://prove2.me/theorems/afd5ee60-e1af-5c95-bd37-ac471df5dfb7
-- title:
--   Cover Dense Alt: norm Degree full rank submodule bounds
-- statement:
--   The Cover Dense Alt construction uses the norm Degree full rank submodule bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/NormDegreeFullRankSubmoduleBounds.lean#L145-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/NormDegreeFullRankSubmoduleBounds.lean#L145-L206

import Definitions.hex_e5.hex_fd.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_NormDegreeLeOfMetricBoundedMap
import Definitions.hex_38.hex_8c.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_NormDegreeFullRankSubmoduleBounds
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

theorem CoverDenseAlt.normDegree_full_rank_submodule_bounds : ∀ (K : Type) [Field K] [NumberField K] (E : HermitianBundle.{0} K) (F : Submodule (𝓞 K) E.carrier), E.rank F = Module.finrank (𝓞 K) E.carrier → E.normDegree F ≤ E.normDegree ⊤ ∧ ∀ d : ℤ, d ≠ 0 → (∀ x : E.carrier, d • x ∈ F) → E.normDegree ⊤ ≤ E.normDegree F + Module.finrank (𝓞 K) E.carrier * Real.log |(d : ℝ)| := by sorry
