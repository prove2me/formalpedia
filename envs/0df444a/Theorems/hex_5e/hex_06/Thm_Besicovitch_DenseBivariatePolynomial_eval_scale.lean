-- Prove2me | Theorems.hex_5e.hex_06.Thm_Besicovitch_DenseBivariatePolynomial_eval_scale
-- name    : Besicovitch.DenseBivariatePolynomial.eval_scale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:55:11.608815+00:00
-- url     : https://prove2.me/theorems/5e068119-facf-57c9-8ee1-bf7d30319832
-- title:
--   Dense Bivariate Polynomial: eval scale
-- statement:
--   The Dense Bivariate Polynomial construction uses the eval scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L211-L218
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L211-L218

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseBivariatePolynomial

theorem Besicovitch.DenseBivariatePolynomial.eval_scale (a : ℚ) (p : DenseBivariatePolynomial) (x y : ℝ) :
    eval (scale a p) x y = a * eval p x y := by sorry
