-- Prove2me | Theorems.hex_d4.hex_09.Thm_D1Bound5_finiteA4_residual_norm_lt_point
-- name    : D1Bound5.finiteA4_residual_norm_lt_point
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T00:38:00.816408+00:00
-- url     : https://prove2.me/theorems/d40996ea-f345-44eb-a4a5-eddb2b7cad92
-- title:
--   Finite A4 residual norm lt point
-- statement:
--   Exact pointwise residual with the actual row factor retained, suitable for the fixed-anchor refinement as well as the uniform family bound.
-- source:
--   D1Bound5/FiniteA4Residual.lean, lines 32-62, SHA-256 07600f0020f6b801979c20d17e6218ab9a02fcb12af8e65d4ba066e8ce92a765. Project: https://github.com/tomislav-math/d1-bound5-lean

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Sym.Basic
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_20.hex_cd.Def_D1Bound5_FiniteA4Matrix_Definitions
import Definitions.hex_b8.hex_df.Def_D1Bound5_FiniteA4Residual_Definitions

section
namespace D1Bound5










theorem _root_.D1Bound5.finiteA4_residual_norm_lt_point (x y c : ℂ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hc : c ≠ 0) (hxy : x ≠ y)
    (hXY : ‖x‖ ≤ ‖y‖) (hXC : 1000 ≤ ‖x‖*‖c‖) (i : Fin 3) :
    ‖finiteA4Residual x y c i‖ <
      (101/100 : ℝ)*(63/524288)*(4^4*‖x-y‖^8/(‖x‖^4*‖y‖^4*‖c‖^7)) /
        (2*‖finiteA4RowFactor x y i‖) := by sorry





end D1Bound5
end
