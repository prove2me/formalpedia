-- Prove2me | Theorems.hex_66.hex_4d.Thm_Formalism_MainNotions_Gaps_RN_length_quot_span_singleton_dvr
-- name    : Formalism.MainNotions.Gaps.RN.length_quot_span_singleton_dvr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T20:13:10.222034+00:00
-- url     : https://prove2.me/theorems/664da9ed-eb31-4157-8a05-8879a365fe2e
-- title:
--   RN: length quot span singleton dvr
-- statement:
--   The RN construction uses the length quot span singleton dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RecNZFullLen.lean#L80-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RecNZFullLen.lean#L80-L85

import Definitions.hex_60.hex_8e.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RecNZFullFacts
import Definitions.hex_67.hex_71.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RecNZFullLen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.RN
open TensorProduct IsLocalRing IsDiscreteValuationRing

theorem Formalism.MainNotions.Gaps.RN.length_quot_span_singleton_dvr {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (t : O)
    (ht : t ≠ 0) : Module.length O (O ⧸ Ideal.span {t}) = addVal O t := by sorry
