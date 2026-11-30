-- Prove2me | Theorems.hex_4f.hex_0f.Thm_norm_unitary_apply
-- name    : norm_unitary_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:40:25.284915+00:00
-- url     : https://prove2.me/theorems/4f0f3dfe-215a-55b3-9a38-3546d99ec8ee
-- title:
--   norm unitary apply: norm unitary apply
-- statement:
--   The norm unitary apply construction uses the norm unitary apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L933-L940
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L933-L940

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

theorem norm_unitary_apply {U : L2N →L[ℂ] L2N} (hU : U ∈ unitary (L2N →L[ℂ] L2N)) (x : L2N) :
    ‖U x‖ = ‖x‖ := by sorry
