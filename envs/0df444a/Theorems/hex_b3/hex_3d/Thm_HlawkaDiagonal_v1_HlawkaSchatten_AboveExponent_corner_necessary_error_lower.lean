-- Prove2me | Theorems.hex_b3.hex_3d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_necessary_error_lower
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.corner_necessary_error_lower
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T22:15:36.269669+00:00
-- url     : https://prove2.me/theorems/b33dc6e7-cd08-5076-811e-b1b599b722b2
-- title:
--   corner_necessary_error_lower
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.corner_necessary_error_lower.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/CornerNecessaryError.lean; Git blob e7d1f24f4a49db6c8145997d1312207a0510df99; source SHA-256 9ba771160bae807e2b9eb60844e794f3e78e09ee3861ce4a60f94746bdb9ad09; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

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

/-- Original necessary inequality(4) pays inequality(5), including the mixed error denominator. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.corner_necessary_error_lower {s ell R E : ℝ} (hs : 1 < s)
    (hell : ell ∈ Set.Ioo (0 : ℝ) 1) (hR : 0 ≤ R) (hE : E ∈ Set.Ico (0 : ℝ) (1 / 2))
    (hnecessary :
      1 + (1 - E / (1 - E)) ^ (s / (s + 1)) *
        (1 + (ell / (2 - ell)) * (2 : ℝ) ^ (1 - s) * R ^ s) ≤ 1 + ell / (2 - ell)) :
    ((s + 1) / s) * (2 * (1 - ell) + 2 * (R / 2) ^ s) ≤ E / (1 - 2 * E) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
