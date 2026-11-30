-- Prove2me | Theorems.hex_ac.hex_3b.Thm_Matrix_traceMatrixRelativeEntropy_eq_spectral_sums
-- name    : Matrix.traceMatrixRelativeEntropy_eq_spectral_sums
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:23:56.27181+00:00
-- url     : https://prove2.me/theorems/ac3be7c2-7b4e-59e8-8a25-1906cadca678
-- title:
--   Matrix: trace Matrix Relative Entropy eq spectral sums
-- statement:
--   Trace matrix relative entropy as spectral sums for Hermitian inputs.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L1545-L1555
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L1545-L1555

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Definitions.hex_36.hex_b1.Def_SLT_MatrixInfra_MatCalc
set_option autoImplicit false
open scoped BigOperators ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator Topology
open MeasureTheory
open NormedSpace
open Module
open Filter
noncomputable section
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem Matrix.traceMatrixRelativeEntropy_eq_spectral_sums
    (A B : Matrix n n ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    traceMatrixRelativeEntropy A B =
      (∑ i, hA.eigenvalues i * Real.log (hA.eigenvalues i)) -
        ∑ i, (star (hB.eigenvectorUnitary : Matrix n n ℝ) * A *
            (hB.eigenvectorUnitary : Matrix n n ℝ)) i i *
          Real.log (hB.eigenvalues i) := by sorry
