-- Prove2me | Theorems.hex_d2.hex_1e.Thm_Matrix_loewner_functionalCalculus_order_hdp
-- name    : Matrix.loewner_functionalCalculus_order_hdp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:37:01.802381+00:00
-- url     : https://prove2.me/theorems/d21effc3-750a-5177-afc9-2f504a678ea1
-- title:
--   Matrix: loewner functional Calculus order hdp
-- statement:
--   HDP Proposition 5.4.4(d), upgrading a scalar inequality to a Loewner-order inequality under a
--   spectral norm bound.
--
--   Mathlib's CFC order theorem is stated spectrally. This wrapper matches the HDP hypothesis
--   `‖X‖ ≤ a`, which ensures every spectral value of the Hermitian matrix `X` lies in `[-a, a]`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L325-L353
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L325-L353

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

theorem Matrix.loewner_functionalCalculus_order_hdp
    {X : Matrix n n ℝ} (hX : X.IsHermitian) {f g : ℝ → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hfg : ∀ x : ℝ, |x| ≤ a → f x ≤ g x) (hXnorm : ‖X‖ ≤ a) :
    hX.cfc f ≤ hX.cfc g := by sorry
