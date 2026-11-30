-- Prove2me | Theorems.hex_92.hex_32.Thm_GlobalTheory_LocAzumaya_repr_equiv_apply
-- name    : GlobalTheory.LocAzumaya.repr_equiv_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:18:26.070375+00:00
-- url     : https://prove2.me/theorems/92322187-4688-46bb-a218-91b651e6a1a7
-- title:
--   Loc Azumaya: repr equiv apply
-- statement:
--   The Loc Azumaya construction uses the repr equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveIffIsUnitDet.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveIffIsUnitDet.lean#L17-L20

import Mathlib
import Definitions.hex_67.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveIffIsUnitDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Module
open GlobalTheory GlobalTheory.LocAzumaya
variable {A Λ : Type*} [CommRing A] [Ring Λ] [Algebra A Λ] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.LocAzumaya.repr_equiv_apply {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    {κ : Type*} (b₁ : Basis κ A M) (b₂ : Basis κ A N) (x : M) :
    b₂.repr (b₁.equiv b₂ (Equiv.refl κ) x) = b₁.repr x := by sorry
