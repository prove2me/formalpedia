-- Prove2me | Theorems.hex_da.hex_37.Thm_Besicovitch_DenseUnivariate_eval_add
-- name    : Besicovitch.DenseUnivariate.eval_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:54:38.747644+00:00
-- url     : https://prove2.me/theorems/da376191-a2d8-55f7-8706-61e5c7cc3a0c
-- title:
--   Dense Univariate: eval add
-- statement:
--   The Dense Univariate construction uses the eval add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L67-L74
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L67-L74

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseUnivariate

theorem Besicovitch.DenseUnivariate.eval_add (p q : DenseUnivariate) (x : ℝ) :
    eval (add p q) x = eval p x + eval q x := by sorry
