-- Prove2me | Theorems.hex_8a.hex_77.Thm_Formalism_MainNotions_UnusedSlot80_BCW_bf_onto
-- name    : Formalism.MainNotions.UnusedSlot80.BCW.bf_onto
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:52:53.258054+00:00
-- url     : https://prove2.me/theorems/8a7738b9-ea47-4560-8fc9-e916f857e54d
-- title:
--   BCW: bf onto
-- statement:
--   The BCW construction uses the bf onto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangeMapMemLattice.lean#L262-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangeMapMemLattice.lean#L262-L271

import Mathlib
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_f9.hex_be.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangeMapMemLattice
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
variable {G : Type} [Group G] {Qp LL LL' O O' : Type} [Field Qp] [Field LL] [Field LL']
  [Algebra Qp LL] [Algebra Qp LL'] [Algebra LL LL'] [IsScalarTower Qp LL LL'] [CommRing O] [IsDomain O]
  [Algebra O LL] [IsFractionRing O LL] [CommRing O'] [Algebra O' LL'] [Algebra O O'] [Algebra O LL']
  [IsScalarTower O O' LL'] [IsScalarTower O LL LL']
  {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V] [Module O V]
  [IsScalarTower O LL V]
  {V₂ : Type} [AddCommGroup V₂] [Module LL V₂] [Module Qp V₂] [IsScalarTower Qp LL V₂] [Module O V₂]
  [IsScalarTower O LL V₂]

theorem Formalism.MainNotions.UnusedSlot80.BCW.bf_onto {f : V →ₗ[LL] V₂} {T : Submodule O V} {T₂ : Submodule O V₂}
    (hon : ∀ y ∈ T₂, ∃ x ∈ T, f x = y) (y : LL' ⊗[LL] V₂) (hy : y ∈ bT (LL' := LL') (O' := O') T₂) :
    ∃ x ∈ bT (LL' := LL') (O' := O') T, bf (LL' := LL') f x = y := by sorry
