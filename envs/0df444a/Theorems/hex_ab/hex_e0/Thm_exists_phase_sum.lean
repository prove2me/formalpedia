-- Prove2me | Theorems.hex_ab.hex_e0.Thm_exists_phase_sum
-- name    : exists_phase_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:27:41.406511+00:00
-- url     : https://prove2.me/theorems/abe09609-6b2d-56f6-aa01-6825c6a2716b
-- title:
--   exists phase sum: exists phase sum
-- statement:
--   Phases realizing `Σ ‖zᵢ‖` as a linear combination.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L913-L929
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L913-L929

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology

theorem exists_phase_sum {n : ℕ} (z : Fin n → ℂ) :
    ∃ ω : Fin n → ℂ, (∀ i, ‖ω i‖ ≤ 1) ∧ ∑ i, ω i * z i = ((∑ i, ‖z i‖ : ℝ) : ℂ) := by sorry
