-- Prove2me | Theorems.hex_69.hex_00.Thm_Formalism_MainNotions_N_delta_input_one_of_local
-- name    : Formalism.MainNotions.N.delta_input_one_of_local
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:06:03.630802+00:00
-- url     : https://prove2.me/theorems/69000015-3145-462d-8717-5dc36450d2ae
-- title:
--   N: delta input one of local
-- statement:
--   The N construction uses the delta input one of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/ArchimedeanSignatureMatchingOfLiftingTheory.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/ArchimedeanSignatureMatchingOfLiftingTheory.lean#L11-L15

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

theorem Formalism.MainNotions.N.delta_input_one_of_local (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (h56 : Formalism.MainNotions.DeltaInvariantLattices.aux₃ D HW F Cm) :
    Formalism.MainNotions.ElementDenominator.adm1 D HW F Cm := by sorry
