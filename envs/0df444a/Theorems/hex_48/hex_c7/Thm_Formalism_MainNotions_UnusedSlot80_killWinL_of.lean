-- Prove2me | Theorems.hex_48.hex_c7.Thm_Formalism_MainNotions_UnusedSlot80_killWinL_of
-- name    : Formalism.MainNotions.UnusedSlot80.killWinL_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:14:14.823276+00:00
-- url     : https://prove2.me/theorems/48c7593b-d36b-5c80-8bfb-3fd4d455707c
-- title:
--   Unused Slot80: kill Win L of
-- statement:
--   The Unused Slot80 construction uses the kill Win L of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/KillWinLOf.lean#L16-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/KillWinLOf.lean#L16-L33

import Definitions.hex_a7.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGammaPi0EqPi0Mul
import Definitions.hex_b4.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalInputsFromLiterature
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_17.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinLOf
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup

theorem Formalism.MainNotions.UnusedSlot80.killWinL_of (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (hAdm : AdmUnivA D HW F Cm) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9 D HW F)
    (hInv : AtCaseA fun l _ K LL hG => Formalism.MainNotions.UnusedSlot80.CutU.InvLevCore ((HW l).W K 1 LL hG)) :
    KillWinL D HW := by sorry
