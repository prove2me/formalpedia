-- Prove2me | Theorems.hex_60.hex_e9.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_rowForm_nonzero_members_of_zero
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry.rowForm_nonzero_members_of_zero
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T22:47:01.967012+00:00
-- url     : https://prove2.me/theorems/60e9a64b-de8a-596d-a81f-0b654b0d6d36
-- title:
--   rowForm_nonzero_members_of_zero
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.Geometry.rowForm_nonzero_members_of_zero.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Geometry/NonzeroMembers.lean; Git blob 903bb1a26adb8ea274a3c53db1ca0fa1578d7160; source SHA-256 8abe936ead73ec230a65c5fb2117b679798cc987ffef89554fc5ca6f7cce975d; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_a6.hex_da.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_AllRow
import Definitions.hex_81.hex_86.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_RowHessian
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_1b.hex_9c.Def_HlawkaSchatten_ScalarBregman
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Theorems.hex_61.hex_a4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_hasDerivAt_rowForm_line
import Theorems.hex_a0.hex_b5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_rowHessianForm_nonneg_of_zero
import Theorems.hex_65.hex_c3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_powerGradient_neg
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Filter
open scoped Topology
/-- A nonzero zero row has no vanishing scalar member of its zero-sum quartet. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry.rowForm_nonzero_members_of_zero {n : ℕ} {p ell : ℝ} (hp : 2 < p)
    (hell0 : 0 < ell) (hell2 : ell < 2) (X : Fin 3 → Fin n → ℝ)
    (hx : ∀ i, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X i))
    (hb : ∀ i, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X i))
    (hw : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X))
    (hrow : ∀ s : Fin 3 → ℝ, 0 ≤ rowForm p ell X s)
    (r : Fin 3 → ℝ) (hzero : rowForm p ell X r = 0) (hr : r ≠ 0) :
    (∀ i : Fin 3, r i ≠ 0) ∧ scalarTotal r ≠ 0 := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
