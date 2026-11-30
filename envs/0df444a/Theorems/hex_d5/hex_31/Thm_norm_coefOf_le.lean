-- Prove2me | Theorems.hex_d5.hex_31.Thm_norm_coefOf_le
-- name    : norm_coefOf_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:32:02.934443+00:00
-- url     : https://prove2.me/theorems/d5311355-c7cb-558a-abc9-2d1c3656714f
-- title:
--   norm coef Of le: norm coef Of le
-- statement:
--   The norm coef Of le construction uses the norm coef Of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L362-L373
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L362-L373

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)

theorem norm_coefOf_le (d : ℂ) : ‖coefOf k d‖ ≤ 2 * |k| * ‖d‖ := by sorry
