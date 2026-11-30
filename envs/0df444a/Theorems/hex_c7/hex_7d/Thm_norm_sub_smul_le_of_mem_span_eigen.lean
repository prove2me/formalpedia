-- Prove2me | Theorems.hex_c7.hex_7d.Thm_norm_sub_smul_le_of_mem_span_eigen
-- name    : norm_sub_smul_le_of_mem_span_eigen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:34:50.5263+00:00
-- url     : https://prove2.me/theorems/c77d0f39-9eb6-544c-93f2-b602abbae63c
-- title:
--   norm sub smul le of mem span eigen: norm sub smul le of mem span eigen
-- statement:
--   On the span of an orthonormal family of eigenvectors of `T` whose eigenvalues are within `M`
--   of `c`, `‖(T - c) y‖ ≤ M ‖y‖`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6824-L6851
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6824-L6851

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]

theorem norm_sub_smul_le_of_mem_span_eigen {ι : Type*} [Fintype ι] {v : ι → E}
    (hv : Orthonormal ℂ v) (T : E →L[ℂ] E) (z : ι → ℂ) (hTv : ∀ i, T (v i) = z i • v i) (c : ℂ)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i, ‖z i - c‖ ≤ M) {y : E}
    (hy : y ∈ Submodule.span ℂ (Set.range v)) : ‖(T - c • 1) y‖ ≤ M * ‖y‖ := by sorry
