-- Prove2me | Theorems.hex_5a.hex_6a.Thm_Matrix_integrableOn_leftRightRelativeEntropyIntegrand_posDef_density
-- name    : Matrix.integrableOn_leftRightRelativeEntropyIntegrand_posDef_density
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:23:45.777432+00:00
-- url     : https://prove2.me/theorems/5a6ad377-8a22-55f7-bf5e-b6d7cf6ddaba
-- title:
--   Matrix: integrable On left Right Relative Entropy Integrand pos Def density
-- statement:
--   The Matrix construction uses the integrable On left Right Relative Entropy Integrand pos Def density property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L1344-L1393
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L1344-L1393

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

theorem Matrix.integrableOn_leftRightRelativeEntropyIntegrand_posDef_density
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    IntegrableOn
      (fun t : ℝ => (t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A B)
      (Set.Ioi (0 : ℝ)) := by sorry
