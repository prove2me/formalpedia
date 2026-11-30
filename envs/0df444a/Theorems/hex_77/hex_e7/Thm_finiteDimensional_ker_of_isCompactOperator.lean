-- Prove2me | Theorems.hex_77.hex_e7.Thm_finiteDimensional_ker_of_isCompactOperator
-- name    : finiteDimensional_ker_of_isCompactOperator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:22:24.226172+00:00
-- url     : https://prove2.me/theorems/77e758d8-9ac5-569e-af7d-6de70c225829
-- title:
--   finite Dimensional ker of is Compact Operator: finite Dimensional ker of is Compact Operator
-- statement:
--   For `U₀ - 1` compact and `w ≠ 1`, the eigenspace `ker (U₀ - w)` is finite-dimensional.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3626-L3648
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3626-L3648

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]

theorem finiteDimensional_ker_of_isCompactOperator {U₀ : E →L[ℂ] E}
    (hC : IsCompactOperator ((U₀ - 1 : E →L[ℂ] E) : E → E)) {w : ℂ} (hw : w ≠ 1) :
    FiniteDimensional ℂ (LinearMap.ker ((U₀ - w • 1 : E →L[ℂ] E) : E →ₗ[ℂ] E)) := by sorry
