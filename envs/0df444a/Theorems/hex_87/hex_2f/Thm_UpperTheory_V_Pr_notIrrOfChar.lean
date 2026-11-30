-- Prove2me | Theorems.hex_87.hex_2f.Thm_UpperTheory_V_Pr_notIrrOfChar
-- name    : UpperTheory.V.Pr.notIrrOfChar
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:12:13.556749+00:00
-- url     : https://prove2.me/theorems/872f758f-168c-5549-bb5a-4b50cb003ef3
-- title:
--   Pr: not Irr Of Char
-- statement:
--   The Pr construction uses the not Irr Of Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/NotIrrOfChar.lean#L62-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/NotIrrOfChar.lean#L62-L98

import Definitions.hex_6e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IsUnitOrIsUnitOfAddOne
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_19.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_NotIrrOfChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial UpperTheory.V.U3 Formalism.MainNotions.N

theorem UpperTheory.V.Pr.notIrrOfChar :
    UpperTheory.V.Pr.NotIrrOfChar := by sorry
