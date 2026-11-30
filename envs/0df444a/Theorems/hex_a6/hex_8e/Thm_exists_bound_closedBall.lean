-- Prove2me | Theorems.hex_a6.hex_8e.Thm_exists_bound_closedBall
-- name    : exists_bound_closedBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:17:44.056152+00:00
-- url     : https://prove2.me/theorems/a68e2d37-d80c-5950-9332-b3972e324deb
-- title:
--   exists bound closed Ball: exists bound closed Ball
-- statement:
--   The exists bound closed Ball construction uses the exists bound closed Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7760-L7764
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7760-L7764

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem exists_bound_closedBall {f : ℂ → ℝ} (hf : ContinuousOn f (closedBall 0 1)) :
    ∃ A, 0 ≤ A ∧ ∀ z ∈ closedBall (0 : ℂ) 1, |f z| ≤ A := by sorry
