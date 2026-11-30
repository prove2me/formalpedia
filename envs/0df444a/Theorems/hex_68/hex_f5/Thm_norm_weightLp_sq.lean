-- Prove2me | Theorems.hex_68.hex_f5.Thm_norm_weightLp_sq
-- name    : norm_weightLp_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:37:59.278132+00:00
-- url     : https://prove2.me/theorems/68f57801-d66d-50db-875c-949b2399c94e
-- title:
--   norm weight Lp sq: norm weight Lp sq
-- statement:
--   The norm weight Lp sq construction uses the norm weight Lp sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8929-L8933
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8929-L8933

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}

theorem norm_weightLp_sq (hw : WeightOK a A) {ψ : ℂ → ℝ}
    (hψ : ψ ∈ testFunctions (ball (0 : ℂ) 1)) :
    ‖weightLp hw hψ‖ ^ 2 = ∫ x in ball (0 : ℂ) 1, (a x ^ 2 * ψ x) * ψ x := by sorry
