-- Prove2me | Theorems.hex_6d.hex_0e.Thm_IntegerBoxSieve_natAbs_eval_le_sum_coeff_mul_pow
-- name    : IntegerBoxSieve.natAbs_eval_le_sum_coeff_mul_pow
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T20:54:19.106872+00:00
-- url     : https://prove2.me/theorems/6d0e9238-fdbf-5ee8-a7df-99d5d989e9f4
-- title:
--   Coefficient bound for an integer polynomial evaluation
-- statement:
--   For a multivariate integral polynomial F and an assignment u with |u_i|≤M, the absolute value of F(u) is bounded by the sum of absolute values of its supported coefficients times (M+1)^{deg_total F}.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/LargePrimeFiber.lean#L74-L92

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_21.hex_1a.Def_FourCubesMinimum_FourCubes_IntegerBoxSieve

set_option autoImplicit false

namespace IntegerBoxSieve

open scoped Classical





/-- The sum of the absolute values of the coefficients gives a uniform
growth bound on an integer box. -/
theorem natAbs_eval_le_sum_coeff_mul_pow {σ : Type*} [Fintype σ] (F : MvPolynomial σ ℤ)
    (u : σ → ℤ) (M : ℕ) (h : ∀ i, (u i).natAbs ≤ M) :
    (F.eval u).natAbs ≤ (∑ m ∈ F.support, (F.coeff m).natAbs) * (M+1)^F.totalDegree := by sorry





end IntegerBoxSieve
