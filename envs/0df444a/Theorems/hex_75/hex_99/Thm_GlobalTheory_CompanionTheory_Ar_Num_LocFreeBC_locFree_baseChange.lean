-- Prove2me | Theorems.hex_75.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeBC_locFree_baseChange
-- name    : GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC.locFree_baseChange
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:49:28.181886+00:00
-- url     : https://prove2.me/theorems/7599f148-ba83-5a5f-9d56-a86a2a246a61
-- title:
--   Loc Free BC: loc Free base Change
-- statement:
--   The Loc Free BC construction uses the loc Free base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MemSpanOverOfMem.lean#L45-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MemSpanOverOfMem.lean#L45-L125

import Mathlib
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC
open GlobalTheory.CompanionTheory.Ar.Num
variable {o Ω : Type*} [CommRing o] [Field Ω] [Algebra o Ω] {E : Type*} [AddCommGroup E] [Module Ω E]

theorem GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC.locFree_baseChange {o Ω Ω₁ : Type} [CommRing o] [Field Ω] [Field Ω₁] [Algebra o Ω]
    [Algebra o Ω₁] [Algebra Ω Ω₁] [IsScalarTower o Ω Ω₁] (R : Subalgebra o Ω)
    (R₁ : Subalgebra o Ω₁) (hR : ∀ a ∈ R, algebraMap Ω Ω₁ a ∈ R₁)
    {E E₁ : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E₁] [Module Ω₁ E₁] [Module Ω E₁]
    [IsScalarTower Ω Ω₁ E₁] (bc : E →ₗ[Ω] E₁) (hbc : IsBaseChange Ω₁ bc) (r : ℕ)
    (L : AddSubgroup E) (h : LocFree R r L) :
    LocFree R₁ r (spanOver R₁ (bc '' (L : Set E))) := by sorry
