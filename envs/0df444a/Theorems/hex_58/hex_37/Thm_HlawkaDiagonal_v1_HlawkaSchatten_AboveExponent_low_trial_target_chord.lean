-- Prove2me | Theorems.hex_58.hex_37.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_low_trial_target_chord
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.low_trial_target_chord
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T21:52:41.677755+00:00
-- url     : https://prove2.me/theorems/5837ee2e-459d-5f24-8911-f38e263dffdd
-- title:
--   low_trial_target_chord
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.low_trial_target_chord.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/LowKnotChord.lean; Git blob 7c025b99cf1063436a8a10baff7e999aad1893d7; source SHA-256 b59ae88b436cb20db20a890f328fd1496f1f21e5a1411ff92e0b6760537cfc82; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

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

/-- Since the actual input sum is at least one, the SAME original epsilon pays the target chord. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.low_trial_target_chord {t a b S B : ℝ} (ht0 : 0 < t)
    (hab : a + b = 1) (ht : t = a * (10 / 17 : ℝ) + b * (1 / 2 : ℝ))
    (hS : 1 ≤ S) :
    a * (((2 - (20057 / 20000 : ℝ) - 9 / 2500) * S) + 20057 / 20000 + 9 / 2500 + B) +
      b * (((2 - (18347 / 20000 : ℝ) - 9 / 2500) * S) + 18347 / 20000 + 9 / 2500 + B) ≤
    (2 - ((29747 / 20000 : ℝ) - (57 / 200 : ℝ) / t)) * S +
      ((29747 / 20000 : ℝ) - (57 / 200 : ℝ) / t) + B := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
