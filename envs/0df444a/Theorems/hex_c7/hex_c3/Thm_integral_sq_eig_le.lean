-- Prove2me | Theorems.hex_c7.hex_c3.Thm_integral_sq_eig_le
-- name    : integral_sq_eig_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:24:48.01467+00:00
-- url     : https://prove2.me/theorems/c7c38507-2c36-50bf-be8c-072440cb4f42
-- title:
--   integral sq eig le: integral sq eig le
-- statement:
--   The integral sq eig le construction uses the integral sq eig le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L772-L776
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L772-L776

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

theorem integral_sq_eig_le (hw : WeightOK a A) {e : Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))} (he : ⟪e, e⟫_ℝ = 1) :
    ∫ x in ball (0 : ℂ) 1, (a x * e x) ^ 2 ≤ A ^ 2 := by sorry
