-- Prove2me | Theorems.hex_5e.hex_61.Thm_inner_eq_zero_of_mem_obSpan
-- name    : inner_eq_zero_of_mem_obSpan
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:25:48.254196+00:00
-- url     : https://prove2.me/theorems/5e618f48-7b62-56f5-bf54-bf330213bd0d
-- title:
--   inner eq zero of mem ob Span: inner eq zero of mem ob Span
-- statement:
--   The inner eq zero of mem ob Span construction uses the inner eq zero of mem ob Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3883-L3894
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3883-L3894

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
omit [FiniteDimensional ℂ F]

theorem inner_eq_zero_of_mem_obSpan {ι : Type*} [Fintype ι] (u : OrthonormalBasis ι ℂ F)
    (s : Finset ι) {x : F} (hx : x ∈ obSpan u s) {j : ι} (hj : j ∉ s) :
    ⟪u j, x⟫_ℂ = 0 := by sorry
