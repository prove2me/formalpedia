-- Prove2me | Theorems.hex_b5.hex_5c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_scalar_actual_value
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow.LowParameters.scalar_actual_value
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T23:36:01.391614+00:00
-- url     : https://prove2.me/theorems/b55cbb6b-f4ee-5e24-8ad3-81ce0d458b77
-- title:
--   scalar_actual_value
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.Checks.MainLow.LowParameters.scalar_actual_value.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainLowActualPowers.lean; Git blob 634252201f47f93112a87af6920b9497996d3201; source SHA-256 eed7d97af8ff60d14fd1de36edcd048a2a6c07001f8595d83b93405dcc15e977; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_64.hex_6f.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_LowActualExponent
import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
import Definitions.hex_02.hex_09.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowScalarFunctional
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
import Theorems.hex_07.hex_83.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_low_actual_power_reconstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

/-- At the actual exponent the scalar functional is exactly primal score minus its original penalty. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow.LowParameters.scalar_actual_value (P : LowParameters) {s x : ℝ}
    (hs : 0 < s) (hx : 0 ≤ x) (i : Fin 3) (d : ℝ) (j : Fin 4) :
    P.scalarFunctional (1 / s) i d j (x ^ s) =
      (P.C j i : ℝ) * x -
        ((if j = 0 then lowTrialLine (1 / s) else 2 - lowTrialLine (1 / s)) *
          (d / s)) * x ^ s + (P.e j : ℝ) * min 1 (x ^ (s + 1)) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
