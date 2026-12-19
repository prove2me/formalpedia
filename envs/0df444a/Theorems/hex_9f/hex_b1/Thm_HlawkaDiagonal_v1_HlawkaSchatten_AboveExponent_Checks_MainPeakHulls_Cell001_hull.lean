-- Prove2me | Theorems.hex_9f.hex_b1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainPeakHulls_Cell001_hull
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakHulls.Cell001.hull
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T05:02:53.040336+00:00
-- url     : https://prove2.me/theorems/9fb10495-7d10-5015-962c-9b90624b4142
-- title:
--   hull
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.Checks.MainPeakHulls.Cell001.hull.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainPeakHulls/Cell001.lean; Git blob 4a19564f6928968f708b1fc5ce5cc5d98f325761; source SHA-256 1308ac95db880091c05fb7b386e6e2cc16c47037cde9d7ab01ff44590bfaa181; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_f2.hex_68.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_PeaksCell1Final
import Definitions.hex_21.hex_e6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakContract
import Definitions.hex_46.hex_0b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakFinal_Cell001
import Definitions.hex_35.hex_f6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakPayloads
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
import Theorems.hex_54.hex_2b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_PeaksCell1_coverage
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakHulls.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainPeak
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakHulls.Cell001.hull (a b m : ℝ)
    (h0 : (19 / 50 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-7 / 10 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (19 / 50 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-7 / 10 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (3 / 5 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    : ∃ w : Fin peakCellPayload001.vertexCount → ℝ,(∀ i,0 ≤ w i) ∧ (∑ i,w i)=1 ∧
      ∀ j : Fin 3,(∑ i,w i*((peakCellPayload001.parameters i).point j:ℝ))=(![a,b,m]:Fin 3 → ℝ) j := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakHulls.Cell001
