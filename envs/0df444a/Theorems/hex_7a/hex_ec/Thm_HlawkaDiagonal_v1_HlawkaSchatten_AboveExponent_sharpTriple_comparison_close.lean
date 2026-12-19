-- Prove2me | Theorems.hex_7a.hex_ec.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpTriple_comparison_close
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.sharpTriple_comparison_close
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T23:40:08.929058+00:00
-- url     : https://prove2.me/theorems/7aec9691-9557-59c6-adf9-edfd027fa3c1
-- title:
--   sharpTriple_comparison_close
-- statement:
--   The unchanged pinned theorem HlawkaSchatten.AboveExponent.sharpTriple_comparison_close. Unexported helpers remain inside this solution.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Comparison/Costs.lean; Git blob feb8271cee00f97759177027560f4793e578cb37; source SHA-256 d969a35aac3c5dd0af4d55eeb1cab82ebbf2ca9c6aa1f180f757f5083a5945b6; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declarations with audited helpers private; mechanical namespace/import/public-data qualification only.

import Definitions.hex_dc.hex_a1.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_Affine
import Definitions.hex_33.hex_51.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_Costs
import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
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
import Theorems.hex_0e.hex_a3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_stationarity

namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff
open HlawkaDiagonal_v1.HlawkaSchatten
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.sharpTriple_comparison_close {p : ℝ} (hp : criticalExponent < p)
    (X : SharpTriple p) (mu theta : ℝ) (Y : Fin 3 → Fin 3 → ℝ)
    (hY : ∀ i m : Fin 3,
      (2 - mu) * _root_.HlawkaSchatten.powerGradient p (Y i m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y i)) +
        mu * _root_.HlawkaSchatten.powerGradient p (stationarityTotal Y m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal Y)) =
      _root_.HlawkaSchatten.powerGradient p (stationarityPair Y (projectionNext i) m /
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y (projectionNext i))) +
      _root_.HlawkaSchatten.powerGradient p (stationarityPair Y (projectionPrev i) m /
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y (projectionPrev i))))
    (hYeq : pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Y 0) (Y 1) (Y 2) =
      (2 - mu) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Y 0) (Y 1) (Y 2) +
        mu * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal Y))
    (hpositive : 0 <
      inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2) - 1 +
        theta * comparisonAlignment p X Y)
    (hcurvature : 0 ≤ comparisonForwardCost p mu X Y - theta * comparisonReverseCost p mu X Y) :
    mu ≤ sharpReciprocal p := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
