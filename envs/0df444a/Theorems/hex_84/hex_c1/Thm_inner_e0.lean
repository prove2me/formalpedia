-- Prove2me | Theorems.hex_84.hex_c1.Thm_inner_e0
-- name    : inner_e0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:25:07.289171+00:00
-- url     : https://prove2.me/theorems/84c14c5d-600b-5483-8707-3508f55ab3a7
-- title:
--   inner e0: inner e0
-- statement:
--   The inner e0 construction uses the inner e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1217-L1218
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1217-L1218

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

theorem inner_e0 (x : L2N) : ⟪e0, x⟫_ℂ = x 0 := by sorry
