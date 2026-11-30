-- Prove2me | Theorems.hex_9a.hex_0e.Thm_contDiff_logPot_of_smooth
-- name    : contDiff_logPot_of_smooth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:41:13.913954+00:00
-- url     : https://prove2.me/theorems/9a0e6195-0f89-5ca6-8fd2-432345244d1e
-- title:
--   cont Diff log Pot of smooth: cont Diff log Pot of smooth
-- statement:
--   The logarithmic potential of a smooth compactly supported function is smooth.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5877-L5901
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5877-L5901

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
variable {h : ℂ → ℝ}

theorem contDiff_logPot_of_smooth (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h) :
    ContDiff ℝ (⊤ : ℕ∞) (logPot h) := by sorry
