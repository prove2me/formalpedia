-- Prove2me | Theorems.hex_79.hex_58.Thm_memLp_truncDisk
-- name    : memLp_truncDisk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:58.112622+00:00
-- url     : https://prove2.me/theorems/7958b8de-c4b9-54e9-b44d-c2f31beff9a2
-- title:
--   mem Lp trunc Disk: mem Lp trunc Disk
-- statement:
--   The mem Lp trunc Disk construction uses the mem Lp trunc Disk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4333-L4338
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4333-L4338

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology

theorem memLp_truncDisk {u : ℂ → ℂ} {x : ℂ} {r : ℝ} (hu : ContinuousOn u (closedBall x r)) :
    MemLp (truncDisk u x r) 2 := by sorry
