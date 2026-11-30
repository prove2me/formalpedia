-- Prove2me | Theorems.hex_61.hex_84.Thm_Hadamard_polynomial_eval_eq_linear_of_natDegree_le_one
-- name    : Hadamard.polynomial_eval_eq_linear_of_natDegree_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:17:18.841631+00:00
-- url     : https://prove2.me/theorems/61846efd-f724-564d-a199-e9ca2d2046f6
-- title:
--   Hadamard: polynomial eval eq linear of nat Degree le one
-- statement:
--   The Hadamard construction uses the polynomial eval eq linear of nat Degree le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Theorem.lean#L29-L34
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Theorem.lean#L29-L34

import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Definitions.hex_29.hex_cf.Def_Hadamard_Theorem
set_option autoImplicit false
open Filter Topology Set Metric
open Hadamard

theorem Hadamard.polynomial_eval_eq_linear_of_natDegree_le_one (p : Polynomial ℂ) (hp : p.natDegree ≤ 1) :
    ∃ a b : ℂ, ∀ z : ℂ, p.eval z = a * z + b := by sorry
