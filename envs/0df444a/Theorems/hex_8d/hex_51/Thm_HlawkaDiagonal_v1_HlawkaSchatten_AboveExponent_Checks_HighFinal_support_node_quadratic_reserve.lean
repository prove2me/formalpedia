-- Prove2me | Theorems.hex_8d.hex_51.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_HighFinal_support_node_quadratic_reserve
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal.support_node_quadratic_reserve
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T04:30:28.640761+00:00
-- url     : https://prove2.me/theorems/8d51ac80-04cb-5b0e-8686-b1741440feff
-- title:
--   support_node_quadratic_reserve
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.Checks.HighFinal.support_node_quadratic_reserve.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/HighFinal/HigherSupportCells.lean; Git blob 0e4a0260b1da09cd04d0951caddfe796a3a5834d; source SHA-256 87aed86aee300473dea9d78f76121ce21e2f1d24c4404c954ec162964f467381; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_88.hex_b6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_OneTResponseSupport
import Definitions.hex_7d.hex_ab.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherNodeCoverage
import Definitions.hex_b7.hex_d7.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherNodeSoundness
import Definitions.hex_82.hex_a6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherNodes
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
import Theorems.hex_27.hex_0f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_HighFinal_all_higher_nodes_real
import Theorems.hex_5f.hex_2b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_HighFinal_support_quadratic_coefficient_nonneg
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal

/-- A present original node supplies the exact quadratic reserve for the requested incident width. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal.support_node_quadratic_reserve (row : Fin 6) (side : Bool) (x width : ℚ)
    (hw : 0 ≤ width) (hnode : nodePresent row side x width = true) :
    let P := parameterAt row
    let i := supportSideI row side
    let Q := P.h * P.U
    let A := (1 - i / Q) * (P.k - i)
    let B := (1 - i / Q) * (P.L - P.k + i)
    let C := 1 - P.L + P.D + i / Q
    HlawkaSchatten.AboveExponent.positiveColumnSupport (P.U : ℝ) (x : ℝ)
      (((P.k - i) * (1 - x) : ℚ) : ℝ) ≤ ((A * x ^ 2 + B * x + C - A * width ^ 2 / 4 : ℚ) : ℝ) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal
