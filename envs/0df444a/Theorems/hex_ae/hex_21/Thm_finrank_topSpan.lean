-- Prove2me | Theorems.hex_ae.hex_21.Thm_finrank_topSpan
-- name    : finrank_topSpan
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:18:20.462128+00:00
-- url     : https://prove2.me/theorems/ae21acbe-172e-591e-bf04-e2c494b4ee69
-- title:
--   finrank top Span: finrank top Span
-- statement:
--   The finrank top Span construction uses the finrank top Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3912-L3919
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3912-L3919

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ} {T : F →ₗ[ℂ] F}

theorem finrank_topSpan (hT : T.IsSymmetric) (hn : finrank ℂ F = n) (k : Fin n) :
    finrank ℂ (topSpan hT hn k) = k.1 + 1 := by sorry
