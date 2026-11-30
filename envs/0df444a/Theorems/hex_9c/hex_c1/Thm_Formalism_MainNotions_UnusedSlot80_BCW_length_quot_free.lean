-- Prove2me | Theorems.hex_9c.hex_c1.Thm_Formalism_MainNotions_UnusedSlot80_BCW_length_quot_free
-- name    : Formalism.MainNotions.UnusedSlot80.BCW.length_quot_free
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:51:18.42723+00:00
-- url     : https://prove2.me/theorems/9cc1334c-25da-5d83-a228-1da159359d18
-- title:
--   BCW: length quot free
-- statement:
--   The BCW construction uses the length quot free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthRestrictNat.lean#L63-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthRestrictNat.lean#L63-L91

import Definitions.hex_f9.hex_be.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangeMapMemLattice
import Definitions.hex_e2.hex_00.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthRestrictNat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.BCW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {O O' : Type} [CommRing O] [CommRing O'] [Algebra O O'] [IsLocalRing O']

theorem Formalism.MainNotions.UnusedSlot80.BCW.length_quot_free {ι : Type} [Fintype ι] (bO : Module.Basis ι O O') (a : O) :
    Module.length O (O' ⧸ Ideal.span {algebraMap O O' a}) =
      Fintype.card ι * Module.length O (O ⧸ Ideal.span {a}) := by sorry
