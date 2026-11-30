-- Prove2me | Theorems.hex_56.hex_99.Thm_sq_le_of_quadratic_nonneg
-- name    : sq_le_of_quadratic_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:44:15.305466+00:00
-- url     : https://prove2.me/theorems/5699e02d-966a-5045-b025-0326ec286187
-- title:
--   sq le of quadratic nonneg: sq le of quadratic nonneg
-- statement:
--   The sq le of quadratic nonneg construction uses the sq le of quadratic nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8325-L8338
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8325-L8338

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem sq_le_of_quadratic_nonneg {a b c : ℝ} (hc : 0 ≤ c) (h : ∀ s : ℝ, 0 ≤ a + 2 * b * s + c * s ^ 2) :
    b ^ 2 ≤ a * c := by sorry
