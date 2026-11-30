-- Prove2me | Theorems.hex_ce.hex_05.Thm_phase_cost
-- name    : phase_cost
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:22:02.782474+00:00
-- url     : https://prove2.me/theorems/ce050ba4-7bc8-5be1-9c1d-b0b83a7345d5
-- title:
--   phase cost: phase cost
-- statement:
--   For an admissible positive unitary path and `0 < α < 2π`, the
--   number of crossings `c_α` in `(0, b)` is finite, and for every `1 ≤ m ≤ c_α`,
--   `α m ≤ ∫₀ᵇ Φ_m(L(t)) dt`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6366-L6402
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6366-L6402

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

theorem phase_cost {b : ℝ} {U : ℝ → E →L[ℂ] E} (hU : IsAdmissiblePath b U)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 2 * Real.pi) :
    crossingCount U α (Ioo 0 b) < ⊤ ∧
      ∀ m : ℕ, 1 ≤ m → (m : ℕ∞) ≤ crossingCount U α (Ioo 0 b) →
        ENNReal.ofReal (α * m) ≤ ∫⁻ t in Icc 0 b, kyFan m (generator U b t) := by sorry
