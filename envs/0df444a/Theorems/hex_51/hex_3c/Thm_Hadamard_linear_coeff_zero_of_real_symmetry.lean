-- Prove2me | Theorems.hex_51.hex_3c.Thm_Hadamard_linear_coeff_zero_of_real_symmetry
-- name    : Hadamard.linear_coeff_zero_of_real_symmetry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:30.477017+00:00
-- url     : https://prove2.me/theorems/513c6675-2130-5a2f-896b-affa89f4eb91
-- title:
--   Hadamard: linear coeff zero of real symmetry
-- statement:
--   **Linear coefficient vanishes for real symmetry**
--
--   Corollary: If additionally a and c are real, then exp(ac) = 1 implies ac = 0.
--   The only real number w with exp(w) = 1 is w = 0.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Theorem.lean#L119-L142
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Theorem.lean#L119-L142

import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Definitions.hex_29.hex_cf.Def_Hadamard_Theorem
set_option autoImplicit false
open Filter Topology Set Metric
open Hadamard

theorem Hadamard.linear_coeff_zero_of_real_symmetry (f P : ℂ → ℂ) (c a : ℝ) (b : ℂ)
    (h_symm : ∀ z, f z = f ((c : ℂ) - z))
    (h_P_symm : ∀ z, P z = P ((c : ℂ) - z))
    (h_factored : ∀ z, f z = Complex.exp ((a : ℂ) * z + b) * P z)
    (h_P_nonzero_0 : P 0 ≠ 0) :
    a * c = 0 := by sorry
