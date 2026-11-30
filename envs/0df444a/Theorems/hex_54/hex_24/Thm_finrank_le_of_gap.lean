-- Prove2me | Theorems.hex_54.hex_24.Thm_finrank_le_of_gap
-- name    : finrank_le_of_gap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:22:46.9303+00:00
-- url     : https://prove2.me/theorems/54242075-7d88-5975-90c4-2d68eed8e4c8
-- title:
--   finrank le of gap: finrank le of gap
-- statement:
--   A subspace on which `U₀ - w` is smaller than a gap on `K₀ᗮ` has dimension at most
--   `dim K₀`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6804-L6819
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6804-L6819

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

theorem finrank_le_of_gap {U₀ : E →L[ℂ] E} {w : ℂ} (K₀ : Submodule ℂ E) [FiniteDimensional ℂ K₀]
    {g : ℝ} (hgap : ∀ x ∈ K₀ᗮ, g * ‖x‖ ≤ ‖(U₀ - w • 1) x‖) (Z : Submodule ℂ E)
    [FiniteDimensional ℂ Z] (hZ : ∀ z ∈ Z, z ≠ 0 → ‖(U₀ - w • 1) z‖ < g * ‖z‖) :
    finrank ℂ Z ≤ finrank ℂ K₀ := by sorry
