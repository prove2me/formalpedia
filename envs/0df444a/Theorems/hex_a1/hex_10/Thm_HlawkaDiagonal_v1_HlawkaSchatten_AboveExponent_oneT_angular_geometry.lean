-- Prove2me | Theorems.hex_a1.hex_10.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_oneT_angular_geometry
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.oneT_angular_geometry
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T22:28:30.566495+00:00
-- url     : https://prove2.me/theorems/a1101bd4-4dc6-57a3-b8ed-2beec7ed8ef4
-- title:
--   oneT_angular_geometry
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.oneT_angular_geometry.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/OneTAngularGeometry.lean; Git blob 5dbcd4099604e0cbdc4815c2a31114b1b408ac4d; source SHA-256 db791a70a98f10ad959b1725c0f4265570dc8f757b9431d71a41026a404dd645; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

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
import Theorems.hex_2f.hex_ee.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_oneT_angular_lower_power
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The exact signs and identities used when the two original costs are added. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.oneT_angular_geometry {s x g z : ℝ} (hs : 2 ≤ s)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hg : g ∈ Set.Icc (0 : ℝ) 1)
    (hz : 0 ≤ z) (hzx : z ≤ x) (hzg : z ≤ g)
    (hangular : x ^ s + g ^ s = 1 + z ^ s) :
    0 ≤ x + g - 1 - z ∧ 0 ≤ x ^ 2 + g ^ 2 - 1 - z ^ 2 ∧ |x - g| ≤ 1 - z ∧
    (x - z) * (1 - x) + (g - z) * (1 - g) =
      (1 + z) * (x + g - 1 - z) - (x ^ 2 + g ^ 2 - 1 - z ^ 2) ∧
    |(x - z) * (1 - x) - (g - z) * (1 - g)| = |x - g| * (x + g - 1 - z) ∧
    2 * (1 + z) * (x + g - 1 - z) = (1 - z) ^ 2 - |x - g| ^ 2 +
      2 * (x ^ 2 + g ^ 2 - 1 - z ^ 2) - (x + g - 1 - z) ^ 2 := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
