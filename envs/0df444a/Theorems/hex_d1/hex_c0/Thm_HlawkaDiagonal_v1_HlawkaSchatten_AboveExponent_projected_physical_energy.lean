-- Prove2me | Theorems.hex_d1.hex_c0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_projected_physical_energy
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.projected_physical_energy
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T21:51:32.963107+00:00
-- url     : https://prove2.me/theorems/d1c0dcd7-4701-5b19-8192-ea6cade888eb
-- title:
--   projected_physical_energy
-- statement:
--   The unchanged pinned theorem HlawkaSchatten.AboveExponent.projected_physical_energy. Unexported helpers remain inside this solution.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Comparison/ProjectedEnergy.lean; Git blob 23f8ca1af1c21da5d9105ef1e2294583bb6dac2a; source SHA-256 c9ae0b36e7e5af3cd9ea14b23f6ee44cbf6178a964e16a8c321cf09844209fe8; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declarations with audited helpers private; mechanical namespace/import/public-data qualification only.

import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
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

namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
set_option autoImplicit false
open scoped BigOperators Topology ContDiff
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten Geometry
/-- Independent row shifts and the total shift combine through the original shared allocation. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.projected_physical_energy
    (x : Fin 3 → Fin 3 → ℝ) (n : Fin 3 → ℝ) (inputEnergy : Fin 3 → ℝ)
    {u d tau r a cd co D M cw totalEnergy : ℝ}
    (hd : d = tau*u) (htau : tau+2*r = 1)
    (hcd : 0 < cd) (hco : 0 < co) (hD : 0 < D) (hM : 0 < M) (hcw : 0 < cw)
    (hbound : 1/cd + tau^2/(2*co) ≤ D)
    (hMbound : (1+2*r)^2/D + M ≤ 2*co)
    (hinput : ∀ i : Fin 3, ∃ f : ℝ,
      let e := fun m => projectionInputError x n u d i m - f*projectionStar u d i m
      cd*(e i)^2 + co*((e (projectionNext i))^2+(e (projectionPrev i))^2) ≤ inputEnergy i)
    (htotal : ∃ gamma : ℝ,
      cw*(∑ m, (projectionTotalError x a m-gamma)^2) ≤ totalEnergy) :
    projectionCoefficient D M cw *
      (∑ i, ((projectionPairError x r i (projectionNext i))^2 +
        (projectionPairError x r i (projectionPrev i))^2)) ≤ (∑ i, inputEnergy i)+totalEnergy := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
