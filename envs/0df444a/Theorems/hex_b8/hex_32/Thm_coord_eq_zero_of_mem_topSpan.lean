-- Prove2me | Theorems.hex_b8.hex_32.Thm_coord_eq_zero_of_mem_topSpan
-- name    : coord_eq_zero_of_mem_topSpan
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:18:22.562127+00:00
-- url     : https://prove2.me/theorems/b832a4c3-9891-59e9-bb91-7c9df251aeef
-- title:
--   coord eq zero of mem top Span: coord eq zero of mem top Span
-- statement:
--   The coord eq zero of mem top Span construction uses the coord eq zero of mem top Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3921-L3932
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3921-L3932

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

theorem coord_eq_zero_of_mem_topSpan (hT : T.IsSymmetric) (hn : finrank ℂ F = n) (k : Fin n)
    {x : F} (hx : x ∈ topSpan hT hn k) (j : Fin n) (hj : k < j) :
    ⟪hT.eigenvectorBasis hn j, x⟫_ℂ = 0 := by sorry
