-- Prove2me | Theorems.hex_77.hex_63.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_low_checked_support
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow.LowParameters.low_checked_support
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T02:26:08.009825+00:00
-- url     : https://prove2.me/theorems/7763d79f-b0b2-5359-ad76-a61b05ac3448
-- title:
--   low_checked_support
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.Checks.MainLow.LowParameters.low_checked_support.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainLowArgumentDomains.lean; Git blob 87acfaa307cdff88d4fa137e15dbaaaf8045bec3; source SHA-256 6b190525a28d567de91c900b66d024d903bbb1fb05ef793094f6ae432dd218a7; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_8b.hex_b8.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowArgumentDomains
import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
import Definitions.hex_a0.hex_54.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowShape
import Definitions.hex_de.hex_dd.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowValue
import Definitions.hex_95.hex_a9.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_Support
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
import Theorems.hex_e1.hex_82.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_checked_support_from_signature
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

/-- The paid literal row supports the actual original-domain arguments at either endpoint. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow.LowParameters.low_checked_support {P : LowParameters} {knot : ℕ}
    {R : HlawkaSchatten.AboveExponent.Checks.Support.Row}
    (hbind : P.check knot R = true) (hcheck : R.check = true) (b : Fin 2)
    (y : ℕ → ℕ → ℝ)
    (hD0 : ∀ j, j < 4 → 0 ≤ y 0 j ∧ y 0 j ≤ (if j = 0 then 2 else 1))
    (hD1 : ∀ j, j < 4 → 0 ≤ y 1 j ∧ y 1 j ≤ (if j = 0 then 2 else 1))
    (hT : ∀ j, j < 3 → (P.endpoints b : ℝ) ≤ y 2 j ∧ y 2 j ≤ 1) :
    (P.expectedSignature knot).value (lowChoose b) y < ((P.expectedSignature knot).target : ℝ) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
