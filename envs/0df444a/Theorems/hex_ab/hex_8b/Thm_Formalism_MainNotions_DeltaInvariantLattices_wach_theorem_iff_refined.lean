-- Prove2me | Theorems.hex_ab.hex_8b.Thm_Formalism_MainNotions_DeltaInvariantLattices_wach_theorem_iff_refined
-- name    : Formalism.MainNotions.DeltaInvariantLattices.wach_theorem_iff_refined
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:43:37.618365+00:00
-- url     : https://prove2.me/theorems/ab8bce93-5dc6-4532-b34c-c514cbad3b86
-- title:
--   Delta Invariant Lattices: wach theorem iff refined
-- statement:
--   The Delta Invariant Lattices construction uses the wach theorem iff refined property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/GammaSemisimpleLocalOfConsequences.lean#L128-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/GammaSemisimpleLocalOfConsequences.lean#L128-L132

import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_7b.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_GammaSemisimpleLocalOfConsequences
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DeltaInvariantLattices
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations

theorem Formalism.MainNotions.DeltaInvariantLattices.wach_theorem_iff_refined (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (C : CmpOf D.loc D.locA HW F) :
    thm1 D HW F C ↔ (WachLatticeFreeGlobal D HW F ∧ WachLatticeMonoidalGlobal D HW F) ∧ P2 D HW F ∧ P3 D HW F C ∧ P4 D HW F C ∧
      P5 D HW F ∧ P6 D HW F ∧ P7 D HW F ∧ P8 D HW F ∧ P9 D HW F ∧ (WachCharacterisation D HW F ∧ WachTwistLocalTheory D HW F) := by sorry
