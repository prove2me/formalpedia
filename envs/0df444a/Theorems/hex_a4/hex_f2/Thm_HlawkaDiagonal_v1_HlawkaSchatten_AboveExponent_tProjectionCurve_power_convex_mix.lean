-- Prove2me | Theorems.hex_a4.hex_f2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_tProjectionCurve_power_convex_mix
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.tProjectionCurve_power_convex_mix
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T23:38:00.494645+00:00
-- url     : https://prove2.me/theorems/a4f2d956-920a-55a6-85c9-53e46058f714
-- title:
--   tProjectionCurve_power_convex_mix
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.tProjectionCurve_power_convex_mix.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/TProjectionConvexity.lean; Git blob e8e403093ade5dee4c39cd6496a998b585c85fd9; source SHA-256 b9bdc16c616c7a655ab1ab16fbb45708d33db84d990ac92898295de237edae12; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_9f.hex_1a.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_TProjectionConvexity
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
import Theorems.hex_a7.hex_b2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_tProjectionCurve_convex_mix
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten.DiagonalConstruction
/-- The p-powers used in the SAME original endpoint score are convex too. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.tProjectionCurve_power_convex_mix {s p G H K a b : ℝ} (hs : 1 ≤ s) (hp : 1 ≤ p)
    (hG : G ∈ Set.Icc (0 : ℝ) 1) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    tProjectionCurve s G (a * H + b * K) ^ p ≤
      a * tProjectionCurve s G H ^ p + b * tProjectionCurve s G K ^ p := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
