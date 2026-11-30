-- Prove2me | Theorems.hex_a4.hex_f1.Thm_continuous_jac
-- name    : continuous_jac
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:19:09.762135+00:00
-- url     : https://prove2.me/theorems/a4f1f257-13d0-59c3-9663-98d7560e0b4d
-- title:
--   continuous jac: continuous jac
-- statement:
--   The continuous jac construction uses the continuous jac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1198-L1203
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1198-L1203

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

theorem continuous_jac (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Continuous (jac G r) := by sorry
