-- Prove2me | Theorems.hex_bf.hex_a8.Thm_integral_norm_truncDisk_sq
-- name    : integral_norm_truncDisk_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:35:09.010471+00:00
-- url     : https://prove2.me/theorems/bfa88af7-6644-53fb-8edf-4e29d13e3a03
-- title:
--   integral norm trunc Disk sq: integral norm trunc Disk sq
-- statement:
--   The integral norm trunc Disk sq construction uses the integral norm trunc Disk sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4346-L4350
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4346-L4350

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology

theorem integral_norm_truncDisk_sq (u : ℂ → ℂ) (x : ℂ) (r : ℝ) :
    ∫ t, ‖truncDisk u x r t‖ ^ 2 = ∫ t in closedBall x r, ‖u t‖ ^ 2 := by sorry
