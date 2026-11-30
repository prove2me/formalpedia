-- Prove2me | Theorems.hex_51.hex_91.Thm_Formalism_MainNotions_G_Joints_twisted_valuation_second_sentence_at
-- name    : Formalism.MainNotions.G.Joints.twisted_valuation_second_sentence_at
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:46:38.303135+00:00
-- url     : https://prove2.me/theorems/5191dc5d-27ee-520b-a607-ba79982a8c22
-- title:
--   Joints: twisted valuation second sentence at
-- statement:
--   The Joints construction uses the twisted valuation second sentence at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1156-L1159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1156-L1159

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.Joints.twisted_valuation_second_sentence_at (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] :
    Formalism.MainNotions.PlaneGramData.EnlargingLettersAtRing O := by sorry
