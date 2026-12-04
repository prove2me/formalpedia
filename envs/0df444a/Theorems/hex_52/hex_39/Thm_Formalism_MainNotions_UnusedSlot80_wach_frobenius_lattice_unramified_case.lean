-- Prove2me | Theorems.hex_52.hex_39.Thm_Formalism_MainNotions_UnusedSlot80_wach_frobenius_lattice_unramified_case
-- name    : Formalism.MainNotions.UnusedSlot80.wach_frobenius_lattice_unramified_case
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:53:09.951347+00:00
-- url     : https://prove2.me/theorems/5239512f-e8c7-5a6a-bf38-23d198afdf5f
-- title:
--   Unused Slot80: wach frobenius lattice unramified case
-- statement:
--   The Unused Slot80 construction uses the wach frobenius lattice unramified case property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/WachFrobeniusLatticeUnramifiedFunctor.lean#L553-L558
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/WachFrobeniusLatticeUnramifiedFunctor.lean#L553-L558

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_c4.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftFOf
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
open WachFrobeniusLattice

theorem Formalism.MainNotions.UnusedSlot80.wach_frobenius_lattice_unramified_case (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (h : FirstFiltrationHypotheses D HW F) :
    FirstFiltrationEtale D HW F := by sorry
