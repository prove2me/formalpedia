-- Prove2me | Theorems.hex_87.hex_5a.Thm_countable_crossing_times_holU
-- name    : countable_crossing_times_holU
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:42:29.66132+00:00
-- url     : https://prove2.me/theorems/875a62ee-e725-5c7b-8969-2f51b29363cb
-- title:
--   countable crossing times hol U: countable crossing times hol U
-- statement:
--   The crossing times of the holonomy path in `(0, 1)` form a countable set.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3024-L3048
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3024-L3048

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem countable_crossing_times_holU {F : ℂ → ℂ} (hG : DifferentiableOn ℂ F (ball 0 1))
    (hinj : InjOn F (ball 0 1)) {k : ℝ} (hk : 0 < k) {α : ℝ} (hα0 : 0 < α)
    (hα : α < 2 * Real.pi) :
    {t ∈ Ioo 0 1 | ∃ x : L2N, x ≠ 0 ∧ holU F k t x = exp (α * I) • x}.Countable := by sorry
