-- Prove2me | Theorems.hex_ca.hex_6e.Thm_exists_gap_of_isCompactOperator
-- name    : exists_gap_of_isCompactOperator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:24:08.636392+00:00
-- url     : https://prove2.me/theorems/ca6e5649-0bd4-469e-8b4c-04d882b87c54
-- title:
--   exists gap of is Compact Operator: exists gap of is Compact Operator
-- statement:
--   **Isolation of the eigenvalue.** For `U₀ - 1` compact and `e^{iα} ≠ 1`, `U₀ - e^{i(α+φ)}`
--   is uniformly bounded below on `ker (U₀ - e^{iα})ᗮ` for `|φ|` small.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3653-L3740
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3653-L3740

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

theorem exists_gap_of_isCompactOperator {U₀ : E →L[ℂ] E}
    (hC : IsCompactOperator ((U₀ - 1 : E →L[ℂ] E) : E → E)) {α : ℝ}
    (hα : exp (α * I) ≠ 1) (K₀ : Submodule ℂ E)
    (hK₀ : ∀ v, (U₀ - exp (α * I) • 1) v = 0 → v ∈ K₀) :
    ∃ η > 0, ∃ g > 0, ∀ φ : ℝ, |φ| ≤ η → ∀ x ∈ K₀ᗮ,
        g * ‖x‖ ≤ ‖(U₀ - exp ((α + φ : ℝ) * I) • 1) x‖ := by sorry
