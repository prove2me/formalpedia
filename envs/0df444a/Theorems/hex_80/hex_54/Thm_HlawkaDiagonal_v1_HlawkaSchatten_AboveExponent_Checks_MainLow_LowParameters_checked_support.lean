-- Prove2me | Theorems.hex_80.hex_54.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_checked_support
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow.LowParameters.checked_support
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T00:32:14.5533+00:00
-- url     : https://prove2.me/theorems/80549be6-d466-5b55-a563-4aa458ab40c1
-- title:
--   checked_support
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.Checks.MainLow.LowParameters.checked_support.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainLowValue.lean; Git blob 40f1845f6e37e056df1260055b5d76cd7d2b6a42; source SHA-256 a572890d81b85973046f32f814e00f3438de3c98386227b013ff4be172b45b39; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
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
import Theorems.hex_40.hex_74.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_check_sound
import Theorems.hex_29.hex_ce.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_rowSignature_value
import Theorems.hex_9d.hex_9d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_Support_Row_check_sound
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
/-- The original checked scalar row pays the exact physical-formula signature, with all domains explicit. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow.LowParameters.checked_support {P : LowParameters} {knot : ℕ} {R : Row}
    (hbind : P.check knot R = true) (hcheck : R.check = true) (choose : ℕ → ℕ)
    (hchoose : ∀ i, i < R.columns.length → choose i < (R.column i).branches.length)
    (y : ℕ → ℕ → ℝ)
    (hy : ∀ i, i < R.columns.length → ∀ j,
      j < ((R.column i).branch (choose i)).requests.length →
      ((((R.column i).branch (choose i)).request j).lo : ℝ) ≤ y i j ∧
        y i j ≤ ((((R.column i).branch (choose i)).request j).hi : ℝ)) :
    (P.expectedSignature knot).value choose y < ((P.expectedSignature knot).target : ℝ) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
