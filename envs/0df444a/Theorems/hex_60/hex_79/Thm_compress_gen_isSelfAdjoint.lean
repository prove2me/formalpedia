-- Prove2me | Theorems.hex_60.hex_79.Thm_compress_gen_isSelfAdjoint
-- name    : compress_gen_isSelfAdjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:13:24.507307+00:00
-- url     : https://prove2.me/theorems/6079a9ef-ecf1-4d58-8b27-f7416a01a0e8
-- title:
--   compress gen is Self Adjoint: compress gen is Self Adjoint
-- statement:
--   The compress gen is Self Adjoint construction uses the compress gen is Self Adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6026-L6035
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6026-L6035

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem compress_gen_isSelfAdjoint {ι : F →L[ℂ] E} {π : E →L[ℂ] F}
    (hadj : ∀ x y, ⟪ι x, y⟫_ℂ = ⟪x, π y⟫_ℂ) {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (π ∘L A ∘L ι) := by sorry
