-- Prove2me | Theorems.hex_b0.hex_1f.Thm_Besicovitch_DenseBivariatePolynomial_eval_scaleRow
-- name    : Besicovitch.DenseBivariatePolynomial.eval_scaleRow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:54:53.57101+00:00
-- url     : https://prove2.me/theorems/b01f24b4-50a3-59b6-92f1-500b0c51778e
-- title:
--   Dense Bivariate Polynomial: eval scale Row
-- statement:
--   The Dense Bivariate Polynomial construction uses the eval scale Row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L229-L236
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L229-L236

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseBivariatePolynomial

theorem Besicovitch.DenseBivariatePolynomial.eval_scaleRow (a : DenseUnivariate) (p : DenseBivariatePolynomial) (x y : ℝ) :
    eval (scaleRow a p) x y = DenseUnivariate.eval a y * eval p x y := by sorry
