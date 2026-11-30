-- Prove2me | Theorems.hex_7e.hex_55.Thm_Formalism_MainNotions_chosenWS_of_cover
-- name    : Formalism.MainNotions.chosenWS_of_cover
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:58:41.40208+00:00
-- url     : https://prove2.me/theorems/7e551ed2-bb0f-5c50-8040-a4d9d0542021
-- title:
--   Main Notions: chosen WS of cover
-- statement:
--   The Main Notions construction uses the chosen WS of cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WeightVectorSmallSharesSeven.lean#L67-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WeightVectorSmallSharesSeven.lean#L67-L80

import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_59.hex_03.Def_Formalism_SharpRestriction_GlobalSchurBounds_WeightVectorSmallSharesSeven
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions
variable {eps : ℝ} (Fm : FamP eps)

theorem Formalism.MainNotions.chosenWS_of_cover (hW : ChosenW Fm) (hc : Fm.CoverAll) : ChosenWS Fm := by sorry
