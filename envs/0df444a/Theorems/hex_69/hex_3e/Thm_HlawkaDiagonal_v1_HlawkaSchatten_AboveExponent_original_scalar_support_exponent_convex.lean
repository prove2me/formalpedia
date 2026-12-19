-- Prove2me | Theorems.hex_69.hex_3e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_original_scalar_support_exponent_convex
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.original_scalar_support_exponent_convex
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T00:18:31.989491+00:00
-- url     : https://prove2.me/theorems/693efbc6-9047-5a37-930b-c08e7a61739d
-- title:
--   original_scalar_support_exponent_convex
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.original_scalar_support_exponent_convex.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/OriginalKnotConvexity.lean; Git blob 5d425bc47e79b79553f93ef27499807b0b29ce14; source SHA-256 40f5fc698c4a54a83013a38cacb1941e792ad79e7041f4c6f292bb95555310aa; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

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
import Theorems.hex_ec.hex_02.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_original_capped_power_exponent_convex
import Theorems.hex_ac.hex_a7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_original_power_exponent_convex
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The complete original scalar supported functional has convex reciprocal-exponent dependence. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.original_scalar_support_exponent_convex {Y tau C e alpha beta : ℝ}
    (hY : 0 ≤ Y) (htau : 0 < tau) (hC : 0 ≤ C) (he : 0 ≤ e) :
    ConvexOn ℝ (Set.Ici tau)
      (fun t : ℝ => C * Y ^ t - (alpha * t + beta) * Y + e * min 1 (Y ^ (1 + t))) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
