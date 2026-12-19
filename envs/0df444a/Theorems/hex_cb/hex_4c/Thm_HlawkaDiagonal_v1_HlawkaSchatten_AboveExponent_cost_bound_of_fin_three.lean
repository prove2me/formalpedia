-- Prove2me | Theorems.hex_cb.hex_4c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_cost_bound_of_fin_three
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.cost_bound_of_fin_three
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T22:45:50.125031+00:00
-- url     : https://prove2.me/theorems/cb4c872c-86d3-5cf3-9006-e6f5d9017b82
-- title:
--   cost_bound_of_fin_three
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.cost_bound_of_fin_three.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Reduction/DimensionAdapter.lean; Git blob ae982d8363b98f45cad30794da63451e4732c39b; source SHA-256 76da18a7f705bcffabc946983046d9cae4645ef326a177f3ad13c8b76525f6ec; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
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
import Theorems.hex_70.hex_80.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_hlawka_iff_cost
import Theorems.hex_0d.hex_2c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_real_bound_of_fin_three
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten.DiagonalConstruction
/-- The same positive reciprocal cost bound passes from three coordinates to any finite type. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.cost_bound_of_fin_three {p l : ℝ} (hp : 1 < p) (hl : 0 < l) (hl1 : l < 1)
    (h3 : ∀ x y z : Fin 3 → ℝ, pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z ≤
      (2 - l) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z + l * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y + z))
    {ι : Type*} [Fintype ι] (x y z : ι → ℝ) :
    pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z ≤
      (2 - l) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z + l * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y + z) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
