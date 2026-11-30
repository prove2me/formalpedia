-- Prove2me | Theorems.hex_d4.hex_80.Thm_Formalism_MainNotions_G_ExtremalProjector_restTrunc_of_nil
-- name    : Formalism.MainNotions.G.ExtremalProjector.restTrunc_of_nil
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:57:55.407742+00:00
-- url     : https://prove2.me/theorems/d480b65a-d5f2-5284-b970-2d09294c4cf9
-- title:
--   Extremal Projector: rest Trunc of nil
-- statement:
--   The Extremal Projector construction uses the rest Trunc of nil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/RestTruncOfNil.lean#L95-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/RestTruncOfNil.lean#L95-L109

import Definitions.hex_77.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPair
import Definitions.hex_2a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestTruncOfNil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory

theorem Formalism.MainNotions.G.ExtremalProjector.restTrunc_of_nil (hN : RestNil) : RestTrunc := by sorry
