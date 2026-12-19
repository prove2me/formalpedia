-- Prove2me | Theorems.hex_cb.hex_4d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_short_angular_numerator
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.corner_short_angular_numerator
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T22:15:37.55378+00:00
-- url     : https://prove2.me/theorems/cb4dc576-d842-50aa-932d-435aa6bb5bf3
-- title:
--   corner_short_angular_numerator
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.corner_short_angular_numerator.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/CornerColumnAlgebra.lean; Git blob b2ca9b01021a492266191c39af46d70f0d10a87c; source SHA-256 28b1ade402e01213a5b61bc05b3a64760f9ea0b63048cab4ef6a2c3236fe85ce; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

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
import Theorems.hex_29.hex_21.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_rpow_deficit
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Both original short-column angular budgets pay the exact signed numerator estimate. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.corner_short_angular_numerator (isT : Bool) {s a b m u v V W X Z z h Q k : ℝ}
    (hs : 1 < s) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (hk : k ∈ Set.Icc (0 : ℝ) 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hz : 0 ≤ z) (hh : 0 ≤ h)
    (hpair1 : 1 + a ≤ a * u + m * Z + a * v + b * z)
    (hpair2 : 1 + a ≤ V + b * X + W + (if isT then -1 else 1) * m * h)
    (hangular1 : k * V ^ s + u ^ s + X ^ s + Z ^ s = 1 + k)
    (hangular2 : k * W ^ s + v ^ s + z ^ s + (if isT then -1 else 1) * h ^ s = 1 + k)
    (hbudget : Q ^ s = X ^ s + Z ^ s + z ^ s + (if isT then -1 else 1) * h ^ s) :
    a * Q ^ s ≤ s * (if isT then b * (X + z) + m * Z else b * (X + z) + m * (Z + h)) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
