-- Prove2me | Theorems.hex_92.hex_db.Thm_Formalism_MainNotions_N_bloch_kato_annihilator_above_l
-- name    : Formalism.MainNotions.N.bloch_kato_annihilator_above_l
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:30:36.450565+00:00
-- url     : https://prove2.me/theorems/92dbed80-793f-52f1-8220-853b6d423d31
-- title:
--   N: bloch kato annihilator above l
-- statement:
--   The N construction uses the bloch kato annihilator above l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/BlochKatoAnnihilatorAboveL.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/BlochKatoAnnihilatorAboveL.lean#L11-L14

import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_bb.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_GaloisConditionFiveExtraOf
import Definitions.hex_24.hex_56.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BlochKatoAnnihilatorAboveL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions

theorem Formalism.MainNotions.N.bloch_kato_annihilator_above_l (D : D7) (i : D.nd.Loc) (h55 : Formalism.MainNotions.LocalSituation.Conclusion5 D) (hO : LitGoodO) :
    Formalism.MainNotions.LargeLevelLemmas.BlochKatoAnnihilators (D := D) i := by sorry
