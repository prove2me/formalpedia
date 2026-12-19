-- Prove2me | Theorems.hex_86.hex_ec.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_original_six_contradiction
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.corner_original_six_contradiction
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T22:25:46.980002+00:00
-- url     : https://prove2.me/theorems/86ec5735-eef5-5d58-ab25-cb3d9a03939f
-- title:
--   corner_original_six_contradiction
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.corner_original_six_contradiction.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/CornerOriginalSix.lean; Git blob c010358fe959770cd6a0025b4f9c1c50c2472e01; source SHA-256 900ae58feea93d5aa58c3e9b950d9f3320dd14271409dd1341aedf2dabd28d6e; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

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
import Theorems.hex_8d.hex_04.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_original_cell_0
import Theorems.hex_23.hex_ff.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_original_cell_1
import Theorems.hex_c9.hex_c8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_original_cell_2
import Theorems.hex_22.hex_13.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_original_cell_3
import Theorems.hex_87.hex_ed.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_original_cell_4
import Theorems.hex_10.hex_22.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_original_cell_5
import Theorems.hex_6f.hex_bf.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_scalar_cell_contradiction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The six original fixed comparisons cover every original low corner exponent. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.corner_original_six_contradiction {s a R Q ell : ℝ}
    (hslo : (17 / 10 : ℝ) ≤ s) (hs2 : s ≤ 2)
    (hR : R ∈ Set.Ioc (0 : ℝ) (4 / 25)) (ha : (23 / 25 : ℝ) ≤ a) (hQ : 0 ≤ Q)
    (hell : ell ∈ Set.Ioo (0 : ℝ) 1)
    (hdelta : (57 / 200 : ℝ) * (s - 171 / 100) ≤ 1 - ell)
    (hangular : a * Q ^ (s - 1) ≤ (s * (2 : ℝ) ^ (1 - 1 / s)) * R)
    (hnecessary : ((s + 1) / s) * (2 * (1 - ell) + 2 * (R / 2) ^ s) ≤
      Q ^ (s + 1) / (1 - 2 * Q ^ (s + 1))) : False := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
