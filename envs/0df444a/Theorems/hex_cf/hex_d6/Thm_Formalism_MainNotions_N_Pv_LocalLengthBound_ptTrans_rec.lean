-- Prove2me | Theorems.hex_cf.hex_d6.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_ptTrans_rec
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.ptTrans_rec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:41:07.727164+00:00
-- url     : https://prove2.me/theorems/cfd6ae0f-98a2-425a-bb0e-e8fc64ce1877
-- title:
--   Local Length Bound: pt Trans rec
-- statement:
--   The Local Length Bound construction uses the pt Trans rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/PtTransRec.lean#L14-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/PtTransRec.lean#L14-L175

import Mathlib
import Definitions.hex_61.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsExpSmulA
import Definitions.hex_85.hex_92.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ZpowNeOneOfClose
import Definitions.hex_eb.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_PtTransRec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
set_option maxHeartbeats 800000

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.ptTrans_rec (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9 D HW F) :
    Formalism.MainNotions.WachCoordinates.AtCaseA fun l _ K LL h => PtTrans ((HW l).W K 1 LL h.2.2) := by sorry
