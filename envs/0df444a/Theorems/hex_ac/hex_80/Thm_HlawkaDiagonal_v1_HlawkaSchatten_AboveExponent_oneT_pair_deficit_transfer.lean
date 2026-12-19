-- Prove2me | Theorems.hex_ac.hex_80.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_oneT_pair_deficit_transfer
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.oneT_pair_deficit_transfer
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T21:55:47.164295+00:00
-- url     : https://prove2.me/theorems/ac80ee93-1559-5dad-b2e6-5fef7f8d9c2b
-- title:
--   oneT_pair_deficit_transfer
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.oneT_pair_deficit_transfer.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Geometry/OneTPairTransfer.lean; Git blob 945ab873eea52847ed3e7fba6626519bbe125fb8; source SHA-256 b11dce64404d42422e1ee174e6a867816f544b1068af47c518f98344d28472b7; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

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
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The actual minimum-length deficit pays either branch of the original scalar-envelope transfer. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.oneT_pair_deficit_transfer {L k Q i x z t Y D b m d : ℝ}
    (hL : L < 1) (hkL : k ≤ L) (hi : 0 ≤ i) (hik : i ≤ k)
    (hQ : 0 < Q) (hkQ : k < Q) (hdisc : (L + Q - k) ^ 2 < 4 * (Q - k))
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) x)
    (hb : 0 ≤ b) (hm : 0 ≤ m) (hd : 0 ≤ d)
    (hgeom : m * (x - z) = b * (t - x) + d * x)
    (hdef : min b m * (i / Q) ≤ d)
    (henv : Y ≤ 1 - L + D + (L - (k - i) * (1 - x)) * x +
      (L - (L - (k - i) * (1 - x))) * t +
      (1 - (L - (k - i) * (1 - x)) * x) * (i / Q))
    (henv0 : Y ≤ 1 - L + D + (L - k * (1 - x)) * x +
      (L - (L - k * (1 - x))) * t) :
    m * (x - z) * (L - (k - i) * (1 - x)) ≤
      b * (L * (t - Y) + (1 - L) * (1 - Y) + D) + d := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
