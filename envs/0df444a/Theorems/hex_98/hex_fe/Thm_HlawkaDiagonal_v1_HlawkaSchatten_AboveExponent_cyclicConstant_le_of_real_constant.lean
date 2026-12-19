-- Prove2me | Theorems.hex_98.hex_fe.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_cyclicConstant_le_of_real_constant
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.cyclicConstant_le_of_real_constant
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T22:25:48.433007+00:00
-- url     : https://prove2.me/theorems/98fe04c9-2041-5cc4-84cd-13b1492b480a
-- title:
--   cyclicConstant_le_of_real_constant
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.cyclicConstant_le_of_real_constant.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Optimality/LowerBounds.lean; Git blob 30ffb4dd53f8cff4eba4dc9ccd2117c4cfe46126; source SHA-256 4e2647f0815df2f35dfd7231523b3ca6931108cbaadf8bb34947eb379527e9ab; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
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
import Theorems.hex_5e.hex_2b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_cyclicRatio_le_of_real_constant
import Theorems.hex_96.hex_93.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_cyclic_maximum_attained
import Theorems.hex_fe.hex_ac.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_hasHlawkaConstant_fin_three_of_ge
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- The existing attained cyclic maximum is a lower bound in every dimension at least three. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.cyclicConstant_le_of_real_constant {p C : ℝ} (hp : 1 < p) {n : ℕ} (hn : 3 ≤ n)
    (hC : _root_.HlawkaSchatten.HasHlawkaConstant (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p : (Fin n → ℝ) → ℝ) C) : _root_.HlawkaSchatten.DiagonalConstruction.cyclicConstant p ≤ C := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
