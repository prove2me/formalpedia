-- Prove2me | Theorems.hex_b2.hex_43.Thm_Formalism_MainNotions_DeltaInvariantLattices_wach_free_of_properties
-- name    : Formalism.MainNotions.DeltaInvariantLattices.wach_free_of_properties
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T18:12:48.203036+00:00
-- url     : https://prove2.me/theorems/b243a6ac-aee5-42e7-9858-27aa2c65f33e
-- title:
--   Delta Invariant Lattices: wach free of properties
-- statement:
--   The Delta Invariant Lattices construction uses the wach free of properties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/GammaSemisimpleLocalOfConsequences.lean#L122-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/GammaSemisimpleLocalOfConsequences.lean#L122-L123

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

theorem Formalism.MainNotions.DeltaInvariantLattices.wach_free_of_properties {D : Formalism.BasicNotions.D7} {HW : HWOf D.loc} {F : FonOf D.loc D.locA HW}
    (h : P1 D HW F) : WachLatticeFreeGlobal D HW F := by sorry
