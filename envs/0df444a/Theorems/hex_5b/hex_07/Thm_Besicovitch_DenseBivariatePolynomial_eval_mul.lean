-- Prove2me | Theorems.hex_5b.hex_07.Thm_Besicovitch_DenseBivariatePolynomial_eval_mul
-- name    : Besicovitch.DenseBivariatePolynomial.eval_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:54:59.029662+00:00
-- url     : https://prove2.me/theorems/5b07918e-6496-51d6-81e9-cf293e3f5186
-- title:
--   Dense Bivariate Polynomial: eval mul
-- statement:
--   The Dense Bivariate Polynomial construction uses the eval mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L238-L242
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L238-L242

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseBivariatePolynomial

theorem Besicovitch.DenseBivariatePolynomial.eval_mul (p q : DenseBivariatePolynomial) (x y : ℝ) :
    eval (mul p q) x y = eval p x y * eval q x y := by sorry
