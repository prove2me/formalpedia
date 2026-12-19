-- Prove2me | Theorems.hex_59.hex_6c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFloorFinal_certificate_batch_010
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.certificate_batch_010
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T04:29:46.305869+00:00
-- url     : https://prove2.me/theorems/596c0558-695b-591e-afc5-03a1d6896734
-- title:
--   certificate_batch_010
-- statement:
--   The conjunction of the exact original finite certificate statements.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainFloorFinal/Cell004.lean; Git blob 0510b27ce780bb66db223080c07556e032f0f3f3; source SHA-256 6f26000dddd6462aad265ed3730afa3e7156110a407323e21c98e79aaa74584c; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_31.hex_29.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFinal_MainBatch011
import Definitions.hex_4a.hex_da.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFinal_MainBatch012
import Definitions.hex_8f.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorContract
import Definitions.hex_3f.hex_10.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorFinal_Cell004
import Definitions.hex_5f.hex_48.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorFinal_Cell005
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
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.certificate_batch_010 :
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell004.params6.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow541.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell004.params6.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow542.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell004.params6.check 2
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow543.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell004.params6.check 3
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow544.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell004.params6.check 4
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow545.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell004.params7.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow546.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell004.params7.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow547.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell004.params7.check 2
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow548.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell004.params7.check 3
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow549.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell004.params7.check 4
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow550.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005.params0.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow551.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005.params0.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow552.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005.params0.check 2
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow553.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005.params0.check 3
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow554.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005.params0.check 4
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow555.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005.params1.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow556.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005.params1.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow557.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005.params1.check 2
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow558.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005.params1.check 3
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow559.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell005.params1.check 4
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow560.row = true) := by sorry
