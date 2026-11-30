-- Prove2me | Theorems.hex_b9.hex_95.Thm_integrable_truncDisk
-- name    : integrable_truncDisk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:35:07.385203+00:00
-- url     : https://prove2.me/theorems/b995c783-de7e-5452-a24a-c611e4cfb8e1
-- title:
--   integrable trunc Disk: integrable trunc Disk
-- statement:
--   The integrable trunc Disk construction uses the integrable trunc Disk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4340-L4344
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4340-L4344

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology

theorem integrable_truncDisk {u : ℂ → ℂ} {x : ℂ} {r : ℝ} (hu : ContinuousOn u (closedBall x r)) :
    Integrable (truncDisk u x r) := by sorry
