-- Prove2me | Theorems.hex_93.hex_f2.Thm_Besicovitch_DenseBivariatePolynomial_eval_pow
-- name    : Besicovitch.DenseBivariatePolynomial.eval_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:55:26.932257+00:00
-- url     : https://prove2.me/theorems/93f28c0f-5915-53d9-a004-78ca17d0812d
-- title:
--   Dense Bivariate Polynomial: eval pow
-- statement:
--   The Dense Bivariate Polynomial construction uses the eval pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L253-L257
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L253-L257

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseBivariatePolynomial

theorem Besicovitch.DenseBivariatePolynomial.eval_pow (p : DenseBivariatePolynomial) (n : ℕ) (x y : ℝ) :
    eval (pow p n) x y = eval p x y ^ n := by sorry
