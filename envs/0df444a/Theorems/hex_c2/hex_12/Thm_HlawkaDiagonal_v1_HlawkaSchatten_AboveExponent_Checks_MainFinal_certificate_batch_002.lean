-- Prove2me | Theorems.hex_c2.hex_12.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFinal_certificate_batch_002
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_002
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T22:33:48.563281+00:00
-- url     : https://prove2.me/theorems/c212f2b9-9427-5d0a-9b7d-446a7c284e6a
-- title:
--   certificate_batch_002
-- statement:
--   The conjunction of the exact original finite certificate statements.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainFinal/MainBatch001.lean; Git blob 108af15d7bf28a5b95ef1eab9bcc23befa443eb8; source SHA-256 a764d39a35a22206922ffb745a94b97da4fa5d2b71f03e6d50e3c7c6e0cbddab; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_a9.hex_70.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFinal_MainBatch001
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
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_002 :
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow22.row.check = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow23.row.check = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow24.row.check = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow25.row.check = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow26.row.check = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow27.row.check = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow28.row.check = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow29.row.check = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow30.row.check = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow31.row.check = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow32.row.check = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow33.row.check = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow34.row.check = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow35.row.check = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow36.row.check = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow37.row.check = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow38.row.check = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow39.row.check = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow40.row.check = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow41.row.check = true) := by sorry
