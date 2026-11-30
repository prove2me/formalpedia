-- Prove2me | Theorems.hex_b5.hex_25.Thm_CoverDenseAlt_rank_pos
-- name    : CoverDenseAlt.rank_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:42:29.218838+00:00
-- url     : https://prove2.me/theorems/b5251780-4841-5988-b3ad-b4d4c9e169bf
-- title:
--   Cover Dense Alt: rank pos
-- statement:
--   The Cover Dense Alt construction uses the rank pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/SpanLeOfMem.lean#L103-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/SpanLeOfMem.lean#L103-L107

import Definitions.hex_6d.hex_51.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsOrthFull
import Definitions.hex_00.hex_eb.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SpanLeOfMem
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

theorem CoverDenseAlt.rank_pos (E : HermitianBundle.{0} K) {F : Submodule (𝓞 K) E.carrier} (hF : F ≠ ⊥) :
    0 < E.rank F := by sorry
