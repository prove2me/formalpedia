-- Prove2me | Theorems.hex_7a.hex_72.Thm_crossings_of_arc
-- name    : crossings_of_arc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:38:28.548168+00:00
-- url     : https://prove2.me/theorems/7a721162-b342-5bbd-b96f-75a8003e4978
-- title:
--   crossings of arc: crossings of arc
-- statement:
--   Let `0 < a < b₁ ≤ b` and `0 < α < 2π`. If `U(a)` has no eigenvalue with
--   argument in `[α, 2π)`, `e^{iα}` is not an eigenvalue of `U(b₁)`, and `U(b₁)` has `m` orthonormal
--   eigenvectors with arguments in `(α, 2π)`, then `U` has at least `m` crossings of `e^{iα}` in
--   `(a, b₁)`, counted with multiplicity.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L7268-L7544
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L7268-L7544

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
set_option maxHeartbeats 1600000

theorem crossings_of_arc {b : ℝ} {U : ℝ → E →L[ℂ] E} (hU : IsAdmissiblePath b U)
    {a b₁ α : ℝ} (ha : 0 < a) (hab : a < b₁) (hb₁ : b₁ ≤ b) (hα0 : 0 < α)
    (hα : α < 2 * Real.pi)
    (hgap : ∀ θ ∈ Ico α (2 * Real.pi), ∀ x : E, U a x = exp (θ * I) • x → x = 0)
    (hend : ∀ x : E, U b₁ x = exp (α * I) • x → x = 0)
    {m : ℕ} (u : Fin m → E) (hu : Orthonormal ℂ u) (θ : Fin m → ℝ)
    (hθ : ∀ j, θ j ∈ Ioo α (2 * Real.pi)) (heig : ∀ j, U b₁ (u j) = exp (θ j * I) • u j) :
    (m : ℕ∞) ≤ crossingCount U α (Ioo a b₁) := by sorry
