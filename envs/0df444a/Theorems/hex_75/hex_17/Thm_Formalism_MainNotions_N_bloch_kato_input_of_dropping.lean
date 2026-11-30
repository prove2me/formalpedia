-- Prove2me | Theorems.hex_75.hex_17.Thm_Formalism_MainNotions_N_bloch_kato_input_of_dropping
-- name    : Formalism.MainNotions.N.bloch_kato_input_of_dropping
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:05:36.574714+00:00
-- url     : https://prove2.me/theorems/751796de-a206-5992-9d04-50a1cb763077
-- title:
--   N: bloch kato input of dropping
-- statement:
--   The N construction uses the bloch kato input of dropping property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/ArchimedeanSignatureMatchingOfLiftingTheory.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/ArchimedeanSignatureMatchingOfLiftingTheory.lean#L47-L51

import Definitions.hex_a3.hex_22.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_WachRestrictionOfLiftingPackage
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_87.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_ElementDenominator
import Definitions.hex_02.hex_95.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ArchimedeanSignatureMatchingOfLiftingTheory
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

theorem Formalism.MainNotions.N.bloch_kato_input_of_dropping (D : D7)
    (hconds5 : Formalism.MainNotions.LocalSituation.Conclusion5 D) :
    Formalism.MainNotions.ElementDenominator.adm13 D := by sorry
