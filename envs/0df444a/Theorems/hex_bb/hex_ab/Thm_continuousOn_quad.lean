-- Prove2me | Theorems.hex_bb.hex_ab.Thm_continuousOn_quad
-- name    : continuousOn_quad
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:25:24.315225+00:00
-- url     : https://prove2.me/theorems/bbabe0ad-02ea-5bbd-ada3-dcf036370b90
-- title:
--   continuous On quad: continuous On quad
-- statement:
--   The continuous On quad construction uses the continuous On quad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L112-L122
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L112-L122

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem continuousOn_quad (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (x : L2N) :
    ContinuousOn (fun θ => jac G r θ * ‖holW G k r θ x 0‖ ^ 2) (Icc 0 (2 * π)) := by sorry
