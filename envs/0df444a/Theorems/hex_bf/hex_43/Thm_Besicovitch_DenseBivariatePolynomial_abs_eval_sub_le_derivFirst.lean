-- Prove2me | Theorems.hex_bf.hex_43.Thm_Besicovitch_DenseBivariatePolynomial_abs_eval_sub_le_derivFirst
-- name    : Besicovitch.DenseBivariatePolynomial.abs_eval_sub_le_derivFirst
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:55:27.476955+00:00
-- url     : https://prove2.me/theorems/bf43f963-bba7-5bbf-9364-e84f4c4ed826
-- title:
--   Dense Bivariate Polynomial: abs eval sub le deriv First
-- statement:
--   The first formal derivative bounds variation along a horizontal line in the unit square.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L314-L325
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L314-L325

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseBivariatePolynomial

theorem Besicovitch.DenseBivariatePolynomial.abs_eval_sub_le_derivFirst (p : DenseBivariatePolynomial) {x₁ x₂ y : ℝ}
    (hx₁ : |x₁| ≤ 1) (hx₂ : |x₂| ≤ 1) (hy : |y| ≤ 1) :
    |eval p x₂ y - eval p x₁ y| ≤
      (coefficientL1Norm (derivFirst p) : ℝ) * |x₂ - x₁| := by sorry
