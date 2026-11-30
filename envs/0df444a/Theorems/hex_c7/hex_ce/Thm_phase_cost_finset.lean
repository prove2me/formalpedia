-- Prove2me | Theorems.hex_c7.hex_ce.Thm_phase_cost_finset
-- name    : phase_cost_finset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:22:10.597909+00:00
-- url     : https://prove2.me/theorems/c7ceb6c6-bea5-4706-bfdf-bbef334d123a
-- title:
--   phase cost finset: phase cost finset
-- statement:
--   **Crossing cost.** For finitely many crossing times in `(0, b)` with total
--   multiplicity at least `m`, `α m ≤ ∫₀ᵇ Φ_m(L)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6227-L6361
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6227-L6361

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Set Metric Filter Topology Complex MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem phase_cost_finset {b : ℝ} {U : ℝ → E →L[ℂ] E} (hU : IsAdmissiblePath b U)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 2 * Real.pi) (s : Finset ℝ) (hs : ↑s ⊆ Ioo 0 b)
    (m : ℕ) (hm : (m : ℕ∞) ≤ ∑ t ∈ s, crossingMult U α t) :
    ENNReal.ofReal (α * m) ≤ ∫⁻ t in Icc 0 b, kyFan m (generator U b t) := by sorry
