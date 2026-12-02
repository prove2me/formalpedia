-- Prove2me | Theorems.hex_96.hex_6e.Thm_Besicovitch_DenseUnivariate_eval_mul
-- name    : Besicovitch.DenseUnivariate.eval_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:54:38.596545+00:00
-- url     : https://prove2.me/theorems/966e6e5e-3fa3-58f3-ad95-aa6a5aae6000
-- title:
--   Dense Univariate: eval mul
-- statement:
--   The Dense Univariate construction uses the eval mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L93-L97
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L93-L97

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseUnivariate

theorem Besicovitch.DenseUnivariate.eval_mul (p q : DenseUnivariate) (x : ℝ) :
    eval (mul p q) x = eval p x * eval q x := by sorry
