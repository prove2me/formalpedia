-- Prove2me | Theorems.hex_87.hex_a8.Thm_P2M_Formalism_MainNotions_UnusedSlot80_BCW_prj_b__f15483a73aad
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_BCW_prj_b__f15483a73aad
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:33:56.570613+00:00
-- url     : https://prove2.me/theorems/87a8771b-7f0e-497b-80fc-2926352f9b5a
-- title:
--   P2 M Formalism Main Notions Unused Slot80 BCW prj b  f15483a73aad: P2 M Formalism Main Notions Unused Slot80 BCW prj b  f15483a73aad
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 BCW prj b  f15483a73aad construction uses the P2 M Formalism Main Notions Unused Slot80 BCW prj b  f15483a73aad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthRestrictNat.lean#L145-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthRestrictNat.lean#L145-L151

import Definitions.hex_f9.hex_be.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangeMapMemLattice
import Definitions.hex_e2.hex_00.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthRestrictNat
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
variable {G : Type} [Group G] {LL LL' : Type} [Field LL] [Field LL'] [Algebra LL LL']

theorem P2M_Formalism_MainNotions_UnusedSlot80_BCW_prj_b__f15483a73aad (φ : LL' →ₗ[LL] LL) {V : Type} [AddCommGroup V] [Module LL V]
    (ρ : Representation LL G V) (g : G) (x : LL' ⊗[LL] V) :
    prj φ V (bρ LL' ρ g x) = ρ g (prj φ V x) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«BCW».«prj_bρ» := P2M_Formalism_MainNotions_UnusedSlot80_BCW_prj_b__f15483a73aad
