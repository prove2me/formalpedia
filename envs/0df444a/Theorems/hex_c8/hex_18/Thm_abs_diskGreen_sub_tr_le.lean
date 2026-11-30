-- Prove2me | Theorems.hex_c8.hex_18.Thm_abs_diskGreen_sub_tr_le
-- name    : abs_diskGreen_sub_tr_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:42:20.554178+00:00
-- url     : https://prove2.me/theorems/c818170b-72bd-5158-8736-832ff0772788
-- title:
--   abs disk Green sub tr le: abs disk Green sub tr le
-- statement:
--   The abs disk Green sub tr le construction uses the abs disk Green sub tr le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6942-L6976
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6942-L6976

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem abs_diskGreen_sub_tr_le {t : ℝ} (ht1 : t ≤ 1) {w η : ℂ} (hw : ‖w‖ ≤ 1) (hη : ‖η‖ ≤ 1)
    (hne : w ≠ η) :
    |diskGreen w η - diskGreenTr t w η| ≤ (ball w t).indicator (fun η => |Real.log ‖w - η‖| / π) η := by sorry
