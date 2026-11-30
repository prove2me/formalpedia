-- Prove2me | Theorems.hex_d0.hex_06.Thm_integral_abs_diskGreen_le
-- name    : integral_abs_diskGreen_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:41:59.041896+00:00
-- url     : https://prove2.me/theorems/d0060a25-05e6-50a4-b1fb-9dd10e08557d
-- title:
--   integral abs disk Green le: integral abs disk Green le
-- statement:
--   The integral abs disk Green le construction uses the integral abs disk Green le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6458-L6467
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6458-L6467

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate

theorem integral_abs_diskGreen_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∫ η in ball (0 : ℂ) 1, |diskGreen w η| ≤
      √(volume.real (ball (0 : ℂ) 1)) * √greenL2Const := by sorry
