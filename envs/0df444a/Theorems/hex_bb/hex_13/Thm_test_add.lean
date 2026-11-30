-- Prove2me | Theorems.hex_bb.hex_13.Thm_test_add
-- name    : test_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:44:13.374887+00:00
-- url     : https://prove2.me/theorems/bb13504c-9731-5f72-8556-42860b7f1611
-- title:
--   test add: test add
-- statement:
--   The test add construction uses the test add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8320-L8323
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8320-L8323

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem test_add {p r : ℂ → ℝ} (hp : p ∈ testFunctions (ball (0 : ℂ) 1))
    (hr : r ∈ testFunctions (ball (0 : ℂ) 1)) (s : ℝ) :
    (fun x => p x + s * r x) ∈ testFunctions (ball (0 : ℂ) 1) := by sorry
