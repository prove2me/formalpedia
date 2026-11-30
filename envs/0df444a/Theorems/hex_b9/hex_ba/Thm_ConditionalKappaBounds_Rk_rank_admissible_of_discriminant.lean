-- Prove2me | Theorems.hex_b9.hex_ba.Thm_ConditionalKappaBounds_Rk_rank_admissible_of_discriminant
-- name    : ConditionalKappaBounds.Rk.rank_admissible_of_discriminant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:15:24.504254+00:00
-- url     : https://prove2.me/theorems/b9bae3fe-cc78-5daf-bca0-0b2505328de0
-- title:
--   Rk: rank admissible of discriminant
-- statement:
--   The Rk construction uses the rank admissible of discriminant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/RankTruncation/RkLemmaBridge.lean#L42-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/RankTruncation/RkLemmaBridge.lean#L42-L62

import Mathlib
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3a.hex_5b.Def_Formalism_SharpRestriction_Divisibility_RankTruncation_RkLemma
import Definitions.hex_fc.hex_ae.Def_Formalism_SharpRestriction_Divisibility_RankTruncation_RkLemmaBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ConditionalKappaBounds ConditionalKappaBounds.Rk
open Formalism.BasicNotions Formalism.MainNotions

theorem ConditionalKappaBounds.Rk.rank_admissible_of_discriminant (hc : RkProp) (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch)
    (hT : DPle D X) (CRd : ℝ) (hC : 6 ≤ CRd) : ThetaNormsAndLinks.CharacterRankDiscriminant D X CRd := by sorry
