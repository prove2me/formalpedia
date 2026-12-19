-- Prove2me | Theorems.hex_85.hex_27.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_centeredEntropyNorm_lipschitz
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.centeredEntropyNorm_lipschitz
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T00:30:11.981676+00:00
-- url     : https://prove2.me/theorems/852747eb-fd5a-5229-8622-29193bdb5f70
-- title:
--   centeredEntropyNorm_lipschitz
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.centeredEntropyNorm_lipschitz.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/EntropyLipschitz.lean; Git blob 6463d80bce6578fee5d31cc2d67642a6f5a2595c; source SHA-256 d8084d1ae91aa6b11bf99ea41d7616d5b554b58ad64d40cbc56e95aa9e290909; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_2d.hex_20.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_EntropyValues
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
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
import Theorems.hex_aa.hex_92.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_centeredEntropyGradient_dual_bound
import Theorems.hex_23.hex_b5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_centeredEntropyNorm_abs_le
import Theorems.hex_ea.hex_a7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_centeredEntropyNorm_hasDerivAt_line
import Theorems.hex_70.hex_f0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_neg
import Theorems.hex_e5.hex_16.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_nonneg
import Theorems.hex_10.hex_01.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_smul
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Set
/-- The global transport includes every signed segment and all zero coordinates. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.centeredEntropyNorm_lipschitz {p : ℝ}
    (hp : p ∈ Set.Icc (27 / 10 : ℝ) (17 / 4)) (x y : Fin 3 → ℝ) :
    |centeredEntropyNorm p x - centeredEntropyNorm p y| ≤
      ((13 / 20 : ℝ) * p + 53 / 100) * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x - y) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
