-- Prove2me | Theorems.hex_64.hex_3c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_physical_curvature_length_transfer
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.physical_curvature_length_transfer
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T23:37:33.940759+00:00
-- url     : https://prove2.me/theorems/643c9261-d0b5-53b7-a397-6452dc8c29a9
-- title:
--   physical_curvature_length_transfer
-- statement:
--   The unchanged pinned theorem HlawkaSchatten.AboveExponent.physical_curvature_length_transfer. Unexported helpers remain inside this solution.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Comparison/PhysicalLengthTransfer.lean; Git blob 7457d7e5aeef6aea0e9477b5ba186010a0739f88; source SHA-256 04ef352ed8594577292fce91d6662ab12af91e3aa327f0156702426906b3b361; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declarations with audited helpers private; mechanical namespace/import/public-data qualification only.

import Definitions.hex_33.hex_51.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_Costs
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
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
import Theorems.hex_43.hex_08.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normSupportDefect_of_unit_smul

namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.physical_curvature_length_transfer {p N n m A theta : ℝ}
    (hp : 2 < p) (hN : 0 < N) (hNn : N ≤ n) (hn1 : n ≤ 1) (hm : 0 < m)
    (c X Y : Fin 3 → ℝ) (hc : ∀ i, 0 < c i) (hY : ∀ i, 0 < Y i)
    (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) (hYp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p Y = 1)
    (hleft : ∃ f : ℝ, (∑ i, c i*(N*(X i-Y i)-f*Y i)^2) ≤
      A*(normSupportDefect p (N • X) (m • Y)-theta*normSupportDefect p (m • Y) (N • X)))
    (hright : ∃ f : ℝ, (∑ i, c i*(1*(X i-Y i)-f*Y i)^2) ≤
      A*(normSupportDefect p ((1 : ℝ) • X) (m • Y)-theta*normSupportDefect p (m • Y) ((1 : ℝ) • X))) :
    ∃ f : ℝ, (∑ i, c i*(n*(X i-Y i)-f*Y i)^2) ≤
      A*(normSupportDefect p (n • X) (m • Y)-theta*normSupportDefect p (m • Y) (n • X)) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
