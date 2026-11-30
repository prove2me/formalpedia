-- Prove2me | Theorems.hex_d9.hex_3a.Thm_Formalism_MainNotions_UnusedSlot80_LevR_root_of_unity_primitive
-- name    : Formalism.MainNotions.UnusedSlot80.LevR.root_of_unity_primitive
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:35:58.917581+00:00
-- url     : https://prove2.me/theorems/d93a0623-c15e-50fd-8171-d3e5489fd1f4
-- title:
--   Lev R: root of unity primitive
-- statement:
--   The Lev R construction uses the root of unity primitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalizationQuotientSeparatedDvd.lean#L692-L697
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalizationQuotientSeparatedDvd.lean#L692-L697

import Mathlib
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevR
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)

theorem Formalism.MainNotions.UnusedSlot80.LevR.root_of_unity_primitive (l : ℕ) [Fact l.Prime] : IsPrimitiveRoot ((D.loc l).ζQ 1) l := by sorry
