-- Prove2me | Theorems.hex_d4.hex_ae.Thm_exists_lower_bound_of_injective
-- name    : exists_lower_bound_of_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:22:46.474149+00:00
-- url     : https://prove2.me/theorems/d4ae425d-b040-5873-b756-9f6306c643a7
-- title:
--   exists lower bound of injective: exists lower bound of injective
-- statement:
--   If `U₀ - 1` is compact and `e^{iθ} ≠ 1` is not an eigenvalue of `U₀`, then `U₀ - e^{iθ}` is
--   bounded below.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6789-L6799
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6789-L6799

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

theorem exists_lower_bound_of_injective {U₀ : E →L[ℂ] E}
    (hC : IsCompactOperator ((U₀ - 1 : E →L[ℂ] E) : E → E)) {θ : ℝ} (hθ : exp (θ * I) ≠ 1)
    (hinj : ∀ x, U₀ x = exp (θ * I) • x → x = 0) :
    ∃ g > 0, ∀ x, g * ‖x‖ ≤ ‖(U₀ - exp (θ * I) • 1) x‖ := by sorry
