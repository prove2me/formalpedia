-- Prove2me | Theorems.hex_6e.hex_24.Thm_norm_le_dist_circle
-- name    : norm_le_dist_circle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:19.796317+00:00
-- url     : https://prove2.me/theorems/6e2451ea-ae5e-532b-91de-3906e0c026f9
-- title:
--   norm le dist circle: norm le dist circle
-- statement:
--   The norm le dist circle construction uses the norm le dist circle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3996-L4016
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3996-L4016

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology

theorem norm_le_dist_circle {F : ℂ → ℂ} {L r0 : ℝ} (hr0 : 0 < r0)
    (hL : ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖) (hvan : ∀ ξ : ℂ, ‖ξ‖ = r0 → F ξ = 0) (ξ : ℂ) :
    ‖F ξ‖ ≤ L * |‖ξ‖ - r0| := by sorry
