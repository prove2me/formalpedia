-- Prove2me | Theorems.hex_63.hex_a3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_hasDerivAt_norm_square_slope_line
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.hasDerivAt_norm_square_slope_line
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T21:52:39.342716+00:00
-- url     : https://prove2.me/theorems/63a31288-b9ef-5fec-b7ac-4ee65f656d69
-- title:
--   hasDerivAt_norm_square_slope_line
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.Calculus.hasDerivAt_norm_square_slope_line.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/NormSquareCurvature.lean; Git blob 8c80edcf3432a6d991bce47d8328a427dddc3b8a; source SHA-256 66c8c6fef9a8332d264bfd30dbdf61e461bfac7ff304b4c74b49023dfca7fced; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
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
import Theorems.hex_fd.hex_7a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_hasDerivAt_normSlope_line
import Theorems.hex_24.hex_3a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_hasDerivAt_lpNorm_line
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
open HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
/-- Derivative of the norm-square slope on the same nonzero path point. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.hasDerivAt_norm_square_slope_line {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (t : ℝ)
    (hv : v + t • h ≠ 0) :
    HasDerivAt (fun u : ℝ => 2 * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (v + u • h) * _root_.HlawkaSchatten.DiagonalConstruction.normSlope p (v + u • h) h)
      (2 * (_root_.HlawkaSchatten.DiagonalConstruction.normSlope p (v + t • h) h ^ 2 +
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (v + t • h) * _root_.HlawkaSchatten.DiagonalConstruction.normHessian p (v + t • h) h)) t := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
