-- Prove2me | Theorems.hex_d3.hex_06.Thm_l2NormSq_le_pullback
-- name    : l2NormSq_le_pullback
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:18.244608+00:00
-- url     : https://prove2.me/theorems/d306e1b0-e2ae-59b2-990d-93d01475cfd6
-- title:
--   l2 Norm Sq le pullback: l2 Norm Sq le pullback
-- statement:
--   `L²` norm of a conformal pullback: `‖u‖² ≤ M ‖u ∘ Φ‖²` when `|Φ'|² ≤ M`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L7650-L7668
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L7650-L7668

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Complex

theorem l2NormSq_le_pullback {Ω : Set ℂ} (hΩ : IsOpen Ω) {Φ : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ Ω) (hinj : InjOn Φ Ω) {M : ℝ}
    (hM : ∀ z ∈ Ω, ‖deriv Φ z‖ ^ 2 ≤ M) {u : ℂ → ℝ} (hu : tsupport u ⊆ Φ '' Ω) :
    l2NormSq u ≤ ENNReal.ofReal M * l2NormSq (Ω.indicator (fun z => u (Φ z))) := by sorry
