-- Prove2me | Theorems.hex_80.hex_6b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_oneT_normalized_two_deficits
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.oneT_normalized_two_deficits
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T04:23:38.016383+00:00
-- url     : https://prove2.me/theorems/806bc5a9-9e07-5155-bb37-136e1794a8dd
-- title:
--   oneT_normalized_two_deficits
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.oneT_normalized_two_deficits.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/OneTNormalizedCoupling.lean; Git blob 1e81374be7e5e51c06f765882fb1c49718ae4b37; source SHA-256 c940d8801bfbaf194aec6246f1446cde2c36427c01597046e16a38abc9493a38; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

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
import Theorems.hex_73.hex_5a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_oneT_coupled_reciprocal_deficits
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Both normalized own-length deficits dominate the original joint Holder lower bound. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.oneT_normalized_two_deficits {s P Q a b x g : ℝ} (hs : 2 ≤ s)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haQ : a ≤ Q) (hbP : b ≤ P) (hx : 0 ≤ x) (hg : 0 ≤ g)
    (hlinear : 1 ≤ P * x + Q * g) :
    1 / (x ^ (s / (s - 1)) + g ^ (s / (s - 1)) + 1 / 2 ^ (1 / (s - 1))) ^ (s - 1) ≤
      P ^ s / (1 + a ^ (s / (s - 1))) ^ (s - 1) +
      Q ^ s / (1 + b ^ (s / (s - 1))) ^ (s - 1) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
