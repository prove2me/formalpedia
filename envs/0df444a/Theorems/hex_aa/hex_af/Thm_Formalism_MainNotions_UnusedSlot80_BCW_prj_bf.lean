-- Prove2me | Theorems.hex_aa.hex_af.Thm_Formalism_MainNotions_UnusedSlot80_BCW_prj_bf
-- name    : Formalism.MainNotions.UnusedSlot80.BCW.prj_bf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:52:20.717012+00:00
-- url     : https://prove2.me/theorems/aaafbce7-05f6-5abc-9aa2-c58ec0227d51
-- title:
--   BCW: prj bf
-- statement:
--   The BCW construction uses the prj bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthRestrictNat.lean#L153-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthRestrictNat.lean#L153-L159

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

theorem Formalism.MainNotions.UnusedSlot80.BCW.prj_bf (φ : LL' →ₗ[LL] LL) {V V₂ : Type} [AddCommGroup V] [Module LL V] [AddCommGroup V₂]
    [Module LL V₂] (f : V →ₗ[LL] V₂) (x : LL' ⊗[LL] V) :
    prj φ V₂ (bf (LL' := LL') f x) = f (prj φ V x) := by sorry
