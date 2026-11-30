-- Prove2me | Theorems.hex_b0.hex_ca.Thm_exists_arc_eigenvectors
-- name    : exists_arc_eigenvectors
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:38:35.172322+00:00
-- url     : https://prove2.me/theorems/b0ca7225-220c-5b38-ba1b-059e6f2d8b34
-- title:
--   exists arc eigenvectors: exists arc eigenvectors
-- statement:
--   **Eigenphases on an arc.** Let `U` be
--   unitary with `U - 1` compact and `0 < α < 2π`. If on every nonzero vector of an
--   `m`-dimensional subspace `Y`, `2 Im ⟪y, U y⟫ < cot(α/2) ‖y - U y‖²`, then `U` has `m`
--   orthonormal eigenvectors with eigenvalues `e^{iθ}`, `θ ∈ (α, 2π)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8621-L8825
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8621-L8825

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

theorem exists_arc_eigenvectors {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E))
    (hC : IsCompactOperator ((U - 1 : E →L[ℂ] E) : E → E)) {α : ℝ}
    (hα : α ∈ Ioo 0 (2 * Real.pi)) {m : ℕ} (Y : Submodule ℂ E) [FiniteDimensional ℂ Y]
    (hYm : Module.finrank ℂ Y = m)
    (hq : ∀ y ∈ Y, y ≠ 0 → 2 * (⟪y, U y⟫_ℂ).im < Real.cot (α / 2) * ‖y - U y‖ ^ 2) :
    ∃ (u : Fin m → E) (θ : Fin m → ℝ), Orthonormal ℂ u ∧
      (∀ i, θ i ∈ Ioo α (2 * Real.pi)) ∧ ∀ i, U (u i) = exp (θ i * I) • u i := by sorry
