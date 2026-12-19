-- Prove2me | Theorems.hex_73.hex_da.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_short_column_bounds
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.corner_short_column_bounds
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T22:25:51.213835+00:00
-- url     : https://prove2.me/theorems/73da155a-b61c-5a40-850a-612132dff6b5
-- title:
--   corner_short_column_bounds
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.corner_short_column_bounds.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/CornerShortBounds.lean; Git blob 36407e8b3dff403a0539676dbc120331b93cc6b0; source SHA-256 f77d56952eded8d9a15e269e3f7b8c250c85cd9db4f669bfb1d96588256b1e9b; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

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
import Theorems.hex_d2.hex_32.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_holder_coefficient_ge_one
import Theorems.hex_96.hex_e4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_mixed_other_diagonal
import Theorems.hex_86.hex_bc.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_mixed_power_domains
import Theorems.hex_69.hex_6c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_positive_power_domains
import Theorems.hex_cb.hex_4d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_short_angular_numerator
import Theorems.hex_3c.hex_1c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_short_missing_length
import Theorems.hex_46.hex_32.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_two_term_holder
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Both original short-column branches pay the length and angular bootstrap inputs. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.corner_short_column_bounds (isT : Bool) {s a b m u v V W X Z z h Q k : ℝ}
    (hs : 1 < s) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : 0 ≤ b) (hm : 0 < m)
    (hk : k ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hV : 0 ≤ V) (hW : 0 ≤ W) (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hz : 0 ≤ z) (hh : 0 ≤ h) (hQ : 0 ≤ Q)
    (hpair1 : 1 + a ≤ a * u + m * Z + a * v + b * z)
    (hpair2 : 1 + a ≤ V + b * X + W + (if isT then -1 else 1) * m * h)
    (hcross : isT = true → 1 + a ≤ a * u + m * Z + W - m * h)
    (hT : isT = true → W ≤ 1 ∧ h ≤ z)
    (hangular1 : k * V ^ s + u ^ s + X ^ s + Z ^ s = 1 + k)
    (hangular2 : k * W ^ s + v ^ s + z ^ s + (if isT then -1 else 1) * h ^ s = 1 + k)
    (hbudget : Q ^ s = X ^ s + Z ^ s + z ^ s + (if isT then -1 else 1) * h ^ s) :
    1 - a ≤ (b + m) * Q ∧
      a * Q ^ (s - 1) ≤ (s * (2 : ℝ) ^ (1 - 1 / s)) * (b + m) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
