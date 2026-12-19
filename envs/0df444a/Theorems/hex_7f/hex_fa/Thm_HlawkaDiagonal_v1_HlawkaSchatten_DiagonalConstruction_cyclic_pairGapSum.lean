-- Prove2me | Theorems.hex_7f.hex_fa.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_cyclic_pairGapSum
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction.cyclic_pairGapSum
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T21:51:46.814857+00:00
-- url     : https://prove2.me/theorems/7ffa036b-a107-5adc-812c-db63def5e21e
-- title:
--   cyclic_pairGapSum
-- statement:
--   The unchanged original support theorem HlawkaSchatten.DiagonalConstruction.cyclic_pairGapSum.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/DiagonalConstruction/CyclicWitness.lean; Git blob 323d66cef0e1327967b0188b2124b0acacaef325; source SHA-256 5e1154ea3f65b3d47d17f8fcbd04e8ec91744fb9d95c131da7ffc0f6e5499fb8; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_b1.hex_33.Def_HlawkaSchatten_DiagonalConstruction_CyclicWitness
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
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
import Theorems.hex_96.hex_e1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_cyclicX
import Theorems.hex_81.hex_5d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_cyclicXY
import Theorems.hex_bd.hex_35.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_cyclicXZ
import Theorems.hex_bf.hex_53.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_cyclicY
import Theorems.hex_2d.hex_99.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_cyclicYZ
import Theorems.hex_a0.hex_e6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_cyclicZ
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction

/-- The pair-deficit sum of the cyclic family equals `6A - 3B`. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction.cyclic_pairGapSum {p t : ℝ} (ht : 0 ≤ t) :
    _root_.HlawkaSchatten.pairGapSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicX t) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicY t) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicZ t) =
      6 * _root_.HlawkaSchatten.DiagonalConstruction.cyclicA p t - 3 * _root_.HlawkaSchatten.DiagonalConstruction.cyclicB p t := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
