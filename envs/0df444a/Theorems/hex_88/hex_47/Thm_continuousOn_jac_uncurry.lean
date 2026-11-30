-- Prove2me | Theorems.hex_88.hex_47.Thm_continuousOn_jac_uncurry
-- name    : continuousOn_jac_uncurry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:25:14.882129+00:00
-- url     : https://prove2.me/theorems/8847ea6f-2a72-5042-b548-e2e1bbcdf170
-- title:
--   continuous On jac uncurry: continuous On jac uncurry
-- statement:
--   The continuous On jac uncurry construction uses the continuous On jac uncurry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1493-L1496
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1493-L1496

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem continuousOn_jac_uncurry (hG : DifferentiableOn ℂ G (ball 0 1)) {b : ℝ} (hb : b < 1) :
    ContinuousOn (Function.uncurry (jac G)) (Icc 0 b ×ˢ univ) := by sorry
