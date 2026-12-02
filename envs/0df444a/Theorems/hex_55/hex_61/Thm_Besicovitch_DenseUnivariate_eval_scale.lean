-- Prove2me | Theorems.hex_55.hex_61.Thm_Besicovitch_DenseUnivariate_eval_scale
-- name    : Besicovitch.DenseUnivariate.eval_scale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:54:40.466735+00:00
-- url     : https://prove2.me/theorems/55612a4f-dd78-50e8-bffc-e996ab81aa75
-- title:
--   Dense Univariate: eval scale
-- statement:
--   The Dense Univariate construction uses the eval scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L76-L83
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L76-L83

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseUnivariate

theorem Besicovitch.DenseUnivariate.eval_scale (a : ℚ) (p : DenseUnivariate) (x : ℝ) :
    eval (scale a p) x = a * eval p x := by sorry
