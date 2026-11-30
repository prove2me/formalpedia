-- Prove2me | Theorems.hex_90.hex_35.Thm_inner_weightLp
-- name    : inner_weightLp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:45:11.073327+00:00
-- url     : https://prove2.me/theorems/9035aba0-2a70-5f7b-b0d5-a5cfc4abc207
-- title:
--   inner weight Lp: inner weight Lp
-- statement:
--   The inner weight Lp construction uses the inner weight Lp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8907-L8912
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8907-L8912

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

theorem inner_weightLp (hw : WeightOK a A) {ψ : ℂ → ℝ} (hψ : ψ ∈ testFunctions (ball (0 : ℂ) 1))
    (e : Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))) : ⟪e, weightLp hw hψ⟫_ℝ = ∫ x in ball (0 : ℂ) 1, e x * (a x * ψ x) := by sorry
