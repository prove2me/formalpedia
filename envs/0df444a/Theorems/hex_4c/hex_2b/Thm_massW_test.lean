-- Prove2me | Theorems.hex_4c.hex_2b.Thm_massW_test
-- name    : massW_test
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:20:03.741171+00:00
-- url     : https://prove2.me/theorems/4c2bbf25-6f4e-5a67-9155-bbdb8ee7e3b6
-- title:
--   mass W test: mass W test
-- statement:
--   The mass W test construction uses the mass W test property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L521-L523
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L521-L523

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}

theorem massW_test (hw : WeightOK a A) {ψ : ℂ → ℝ} (hψ : ψ ∈ testFunctions (ball (0 : ℂ) 1)) :
    massW (fun η => a η ^ 2) ψ = ENNReal.ofReal (∫ x in ball (0 : ℂ) 1, (a x ^ 2 * ψ x) * ψ x) := by sorry
