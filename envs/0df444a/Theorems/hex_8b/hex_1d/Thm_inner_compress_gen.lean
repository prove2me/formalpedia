-- Prove2me | Theorems.hex_8b.hex_1d.Thm_inner_compress_gen
-- name    : inner_compress_gen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:00:00.300038+00:00
-- url     : https://prove2.me/theorems/8b1dc582-bd9d-5995-9781-a267c3f41b1d
-- title:
--   inner compress gen: inner compress gen
-- statement:
--   The inner compress gen construction uses the inner compress gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6021-L6024
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6021-L6024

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
omit [CompleteSpace E] [FiniteDimensional ℂ F]

theorem inner_compress_gen {ι : F →L[ℂ] E} {π : E →L[ℂ] F}
    (hadj : ∀ x y, ⟪ι x, y⟫_ℂ = ⟪x, π y⟫_ℂ) (A : E →L[ℂ] E) (x y : F) :
    ⟪x, (π ∘L A ∘L ι) y⟫_ℂ = ⟪ι x, A (ι y)⟫_ℂ := by sorry
