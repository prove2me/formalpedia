-- Prove2me | Theorems.hex_58.hex_0a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_rowForm_pair_weight_bound
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry.rowForm_pair_weight_bound
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T23:38:22.031485+00:00
-- url     : https://prove2.me/theorems/580a841e-7507-5a0a-99c7-bd611396d0ba
-- title:
--   rowForm_pair_weight_bound
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.Geometry.rowForm_pair_weight_bound.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Geometry/PairFloor.lean; Git blob e452d3da02ca898298ede6cd6c426e34349d2762; source SHA-256 3dc51a5435612a23636565f396864d7ea8df0b1fa4aa35d8043398c41ac5ae82; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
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
import Theorems.hex_1e.hex_6e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_rowForm_transposition_cost_bound
import Theorems.hex_61.hex_53.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_rowForm_vertex_cost_bound
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- Each incident inverse pair weight is bounded by the original input coefficient. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry.rowForm_pair_weight_bound {n : ℕ} {p ell : ℝ} (hp : 2 < p)
    (hell0 : 0 < ell) (hell1 : ell < 1)
    (hcost : ∀ a b c : Fin (n + 1) → ℝ, pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c ≤
      (2 - ell) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c + ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (a + b + c))
    (X : Fin 3 → Fin n → ℝ)
    (heq : pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X 0) (X 1) (X 2) =
      (2 - ell) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X 0) (X 1) (X 2) +
        ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X))
    (hx : ∀ i, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X i))
    (hb : ∀ i, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X i))
    (hw : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X))
    (hn : ∀ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X i) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X)) (k : Fin 3) :
    (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X (projectionNext k)) ^ (p - 1))⁻¹ ≤
      (2 - ell) / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X k) ^ (p - 1) ∧
    (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X (projectionPrev k)) ^ (p - 1))⁻¹ ≤
      (2 - ell) / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X k) ^ (p - 1) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
