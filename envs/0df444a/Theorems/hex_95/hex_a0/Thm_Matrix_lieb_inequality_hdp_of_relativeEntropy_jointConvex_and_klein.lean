-- Prove2me | Theorems.hex_95.hex_a0.Thm_Matrix_lieb_inequality_hdp_of_relativeEntropy_jointConvex_and_klein
-- name    : Matrix.lieb_inequality_hdp_of_relativeEntropy_jointConvex_and_klein
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:24:13.450154+00:00
-- url     : https://prove2.me/theorems/95a0861f-6c37-5147-9417-83d020aee54e
-- title:
--   Matrix: lieb inequality hdp of relative Entropy joint Convex and klein
-- statement:
--   Relative-entropy joint convexity plus Klein's inequality imply deterministic Lieb concavity.
--
--   This is the Gibbs-variational route with all analytic inputs made explicit. The remaining shortest
--   path to the unconditional theorem is therefore to prove these two relative-entropy facts, both of
--   which follow from the left/right integral representation above.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L1913-L1975
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L1913-L1975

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

theorem Matrix.lieb_inequality_hdp_of_relativeEntropy_jointConvex_and_klein
    (H : Matrix n n ℝ)
    (hjconv : ∀ ⦃A₁ A₂ B₁ B₂ : Matrix n n ℝ⦄,
      A₁.PosDef → A₂.PosDef → B₁.PosDef → B₂.PosDef →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        let A := a • A₁ + b • A₂
        let B := a • B₁ + b • B₂
        traceMatrixRelativeEntropy A B ≤
          a * traceMatrixRelativeEntropy A₁ B₁ +
            b * traceMatrixRelativeEntropy A₂ B₂)
    (hklein : ∀ ⦃A B : Matrix n n ℝ⦄, A.PosDef → B.PosDef →
      trace (A - B) ≤ traceMatrixRelativeEntropy A B) :
    lieb_inequality_hdp H := by sorry
