-- Prove2me | Theorems.hex_86.hex_00.Thm_Formalism_MainNotions_DeltaInvariantLattices_product_first_zeroth_parts_iff_wach_and_twist
-- name    : Formalism.MainNotions.DeltaInvariantLattices.product_first_zeroth_parts_iff_wach_and_twist
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:29:36.166382+00:00
-- url     : https://prove2.me/theorems/8600e367-6486-4dc3-a5da-adc4d57650de
-- title:
--   Delta Invariant Lattices: product first zeroth parts iff wach and twist
-- statement:
--   The Delta Invariant Lattices construction uses the product first zeroth parts iff wach and twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/GammaSemisimpleLocalOfConsequences.lean#L114-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/GammaSemisimpleLocalOfConsequences.lean#L114-L120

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

theorem Formalism.MainNotions.DeltaInvariantLattices.product_first_zeroth_parts_iff_wach_and_twist (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) :
    product_first_zeroth_parts D HW F ↔ WachCharacterisation D HW F ∧ WachTwistLocalTheory D HW F := by sorry
