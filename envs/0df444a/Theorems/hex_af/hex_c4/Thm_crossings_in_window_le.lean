-- Prove2me | Theorems.hex_af.hex_c4.Thm_crossings_in_window_le
-- name    : crossings_in_window_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:22:55.626622+00:00
-- url     : https://prove2.me/theorems/afc44951-8269-5a23-89cf-8a2fffe0cc1b
-- title:
--   crossings in window le: crossings in window le
-- statement:
--   **Crossings in a window, upper bound (finite dimensions).** If `V(t) - e^{i(α+δ)}` is
--   injective on `[tl, tr]` and the generator is positive definite, then the crossings of `α` in
--   `[tl, tr)` are bounded by the dimension of a subspace on which `V(tr)` is within
--   `‖e^{iδ} - 1‖` of `e^{iα}`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6863-L6942
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6863-L6942

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem crossings_in_window_le {n : ℕ} (hn : finrank ℂ F = n) {V A : ℝ → F →L[ℂ] F}
    {tl tr α δ : ℝ} (hle : tl ≤ tr)
    (hVu : ∀ t ∈ Icc tl tr, V t ∈ unitary (F →L[ℂ] F)) (hVc : ContinuousOn V (Icc tl tr))
    (hVd : ∀ t ∈ Ico tl tr, HasDerivWithinAt V (I • (V t * A t)) (Ici t) t)
    (hAs : ∀ t ∈ Ico tl tr, IsSelfAdjoint (A t))
    (hAsp : ∀ t ∈ Ico tl tr, ∀ x, x ≠ 0 → 0 < RCLike.re ⟪x, A t x⟫_ℂ)
    (hδ0 : 0 < δ) (hδ : δ ≤ Real.pi)
    (hgapA : ∀ t ∈ Icc tl tr, ∀ y, y ≠ 0 → (V t - exp ((α + δ : ℝ) * I) • 1) y ≠ 0)
    (s : Finset ℝ) (hs : ↑s ⊆ Ico tl tr) :
    ∃ Y : Submodule ℂ F, (∑ t ∈ s, crossingMult V α t) ≤ (finrank ℂ Y : ℕ∞) ∧
      ∀ y ∈ Y, ‖(V tr - exp (α * I) • 1) y‖ ≤ ‖exp (δ * I) - 1‖ * ‖y‖ := by sorry
