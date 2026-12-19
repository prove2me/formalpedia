-- Prove2me | Theorems.hex_74.hex_fe.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_peak_discount_power_convex
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.peak_discount_power_convex
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T04:59:13.263351+00:00
-- url     : https://prove2.me/theorems/74fe4f66-c3d4-5677-ae10-0597941fa1f1
-- title:
--   peak_discount_power_convex
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.peak_discount_power_convex.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/PeakDiscountConvexity.lean; Git blob b3036d6a9cf5b0a9cb6e2ecbc6fcfe02c66ab245; source SHA-256 6892eb5919a5ed8231fa00564585ae6d6dfd6ded9e4ed6231952f67d7e9da987; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_d5.hex_af.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_PeakDiscountClosedDomain
import Definitions.hex_64.hex_9b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_PeakDiscountDifferentiation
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
import Theorems.hex_5b.hex_94.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_peak_discount_beta_pos
import Theorems.hex_7f.hex_58.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_peak_discount_c_pos
import Theorems.hex_a7.hex_44.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_peak_discount_closed_log_reserve
import Theorems.hex_b5.hex_22.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_peak_discount_closed_parameter
import Theorems.hex_47.hex_d2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_peak_discount_logSlope_hasDerivAt
import Theorems.hex_05.hex_ed.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_peak_discount_log_hasDerivAt
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Every original last-column scalar bonus, INCLUDING zero angular entry, is convex in t. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.peak_discount_power_convex {Y : ℝ} (hY : 0 ≤ Y) :
    ConvexOn ℝ (Set.Icc (4/13:ℝ) (24/41))
      (fun t => peakDiscountBeta peakDiscountC t*Y^(1+t)) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
