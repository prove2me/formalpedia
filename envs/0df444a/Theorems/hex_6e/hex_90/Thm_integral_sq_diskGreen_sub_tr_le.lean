-- Prove2me | Theorems.hex_6e.hex_90.Thm_integral_sq_diskGreen_sub_tr_le
-- name    : integral_sq_diskGreen_sub_tr_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:42:41.98113+00:00
-- url     : https://prove2.me/theorems/6e9049f5-daed-43ec-ac22-13372535f47c
-- title:
--   integral sq disk Green sub tr le: integral sq disk Green sub tr le
-- statement:
--   The integral sq disk Green sub tr le construction uses the integral sq disk Green sub tr le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7002-L7042
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7002-L7042

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem integral_sq_diskGreen_sub_tr_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    IntegrableOn (fun η => (diskGreen w η - diskGreenTr t w η) ^ 2) (ball 0 1) ∧
    ∫ η in ball (0 : ℂ) 1, (diskGreen w η - diskGreenTr t w η) ^ 2 ≤
      (∫ y in ball (0 : ℂ) t, Real.log ‖y‖ ^ 2) / π ^ 2 := by sorry
