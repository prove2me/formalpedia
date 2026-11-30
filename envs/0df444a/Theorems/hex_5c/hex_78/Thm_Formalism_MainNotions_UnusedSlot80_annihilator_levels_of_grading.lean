-- Prove2me | Theorems.hex_5c.hex_78.Thm_Formalism_MainNotions_UnusedSlot80_annihilator_levels_of_grading
-- name    : Formalism.MainNotions.UnusedSlot80.annihilator_levels_of_grading
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:47:27.615125+00:00
-- url     : https://prove2.me/theorems/5c7803dd-1d6b-50e6-b542-4a396d08fa93
-- title:
--   Unused Slot80: annihilator levels of grading
-- statement:
--   The Unused Slot80 construction uses the annihilator levels of grading property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsOfGrading.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsOfGrading.lean#L16-L28

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_a3.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsOfGrading
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL

theorem Formalism.MainNotions.UnusedSlot80.annihilator_levels_of_grading (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (hK : KillLevFacts D HW) : KillerLevelsTheorem D HW F Cm := by sorry
