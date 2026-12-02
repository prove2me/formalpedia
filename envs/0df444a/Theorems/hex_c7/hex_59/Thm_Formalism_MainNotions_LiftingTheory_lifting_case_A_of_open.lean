-- Prove2me | Theorems.hex_c7.hex_59.Thm_Formalism_MainNotions_LiftingTheory_lifting_case_A_of_open
-- name    : Formalism.MainNotions.LiftingTheory.lifting_case_A_of_open
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:12:38.408223+00:00
-- url     : https://prove2.me/theorems/c75913f8-2d25-5690-9f5c-82ea1303b72c
-- title:
--   Lifting Theory: lifting case A of open
-- statement:
--   The Lifting Theory construction uses the lifting case A of open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3180-L3194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3180-L3194

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem Formalism.MainNotions.LiftingTheory.lifting_case_A_of_open (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (a2 : adm2 D HW F) (a5 : adm5 D HW F) (a6 : adm6 D HW F) (a9 : adm9 D HW F)
    (a13 : adm13 D HW F) (a14 : adm14 D HW F) (a15 : adm15 D HW F) (a18 : adm18 D HW F) (a19 : adm19 D HW F)
    (a21 : Formalism.MainNotions.CrystallineLiftingBounds.adm21 D HW F) (a22 : Formalism.MainNotions.CrystallineLiftingBounds.adm22 D HW F) (a23 : Formalism.MainNotions.CrystallineLiftingBounds.adm23 D HW F) (hWA : WachKillsCaseA D HW F) (hO : liftOpen D HW F)
    (hOA : liftAOpen D HW F) : LiftTheoremCaseA D HW F := by sorry
