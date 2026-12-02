-- Prove2me | Theorems.hex_62.hex_0a.Thm_Besicovitch_DenseUnivariate_hasDerivAt_eval
-- name    : Besicovitch.DenseUnivariate.hasDerivAt_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:54:39.040603+00:00
-- url     : https://prove2.me/theorems/620a36d2-9636-5ae3-99db-1f08c45caf7d
-- title:
--   Dense Univariate: has Deriv At eval
-- statement:
--   Formal differentiation computes the derivative of dense evaluation.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L104-L116
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L104-L116

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseUnivariate

theorem Besicovitch.DenseUnivariate.hasDerivAt_eval (p : DenseUnivariate) (x : ℝ) :
    letI : AddCommGroup ℝ := Real.normedAddCommGroup.toAddCommGroup
    letI : Module ℝ ℝ := NormedField.toNormedSpace.toModule
    HasDerivAt (eval p) (eval (deriv p) x) x := by sorry
