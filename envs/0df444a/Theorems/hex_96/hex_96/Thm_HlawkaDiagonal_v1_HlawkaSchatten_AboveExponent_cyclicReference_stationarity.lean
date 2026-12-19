-- Prove2me | Theorems.hex_96.hex_96.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_cyclicReference_stationarity
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.cyclicReference_stationarity
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T22:33:19.170517+00:00
-- url     : https://prove2.me/theorems/969601d4-d4d8-579e-8412-2d51fadc2660
-- title:
--   cyclicReference_stationarity
-- statement:
--   The unchanged pinned theorem HlawkaSchatten.AboveExponent.cyclicReference_stationarity. Unexported helpers remain inside this solution.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Cyclic/ReferenceData.lean; Git blob f4cbb06b2d62c24f52086134db12e2d2aa1ddcd3; source SHA-256 4c89c10683f9cdd11d5af120ae926221b2d57b4841f2ec9340a356d2b8b1627c; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declarations with audited helpers private; mechanical namespace/import/public-data qualification only.

import Definitions.hex_5d.hex_45.Def_HlawkaDiagonal_v1_Data_AboveExponent_Cyclic_CostValues
import Definitions.hex_89.hex_6e.Def_HlawkaDiagonal_v1_Data_AboveExponent_Cyclic_ReferenceData
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_b1.hex_33.Def_HlawkaSchatten_DiagonalConstruction_CyclicWitness
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Definitions.hex_1b.hex_9c.Def_HlawkaSchatten_ScalarBregman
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
import Theorems.hex_10.hex_c9.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_normSlope_eq_unitGradient
import Theorems.hex_cf.hex_f2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_cyclicReference_norms
import Theorems.hex_40.hex_d0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_hasDerivAt_cyclicCostPerInput
import Theorems.hex_12.hex_e5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_reference_pair_shape
import Theorems.hex_97.hex_57.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_cyclicA_pos
import Theorems.hex_24.hex_3a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_hasDerivAt_lpNorm_line
import Theorems.hex_96.hex_e1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_cyclicX
import Theorems.hex_81.hex_5d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_cyclicXY
import Theorems.hex_0c.hex_e0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_cyclicXYZ
import Theorems.hex_ad.hex_25.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_pos
import Theorems.hex_b7.hex_5e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_zero
import Theorems.hex_df.hex_3b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_powerSum_eq_lpNorm_rpow
import Theorems.hex_bc.hex_f3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_powerSum_root_pred
import Theorems.hex_65.hex_c3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_powerGradient_neg
import Theorems.hex_a8.hex_26.Thm_HlawkaSchatten_powerGradient_mul_self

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
open HlawkaDiagonal_v1.HlawkaSchatten
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.cyclicReference_stationarity {p tau : ℝ} (hp : 2 < p) (ell : ℝ)
    (ht : tau ∈ Ioo (1 / 2 : ℝ) 1)
    (hcost : cyclicCostPerInput p ell tau = 0) (hslope : cyclicCostSlope p ell tau = 0) :
    ∀ i m : Fin 3,
      (2 - ell) * _root_.HlawkaSchatten.powerGradient p (cyclicReference p tau i m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (cyclicReference p tau i)) +
        ell * _root_.HlawkaSchatten.powerGradient p (stationarityTotal (cyclicReference p tau) m /
          _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal (cyclicReference p tau))) =
      _root_.HlawkaSchatten.powerGradient p (stationarityPair (cyclicReference p tau) (projectionNext i) m /
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair (cyclicReference p tau) (projectionNext i))) +
      _root_.HlawkaSchatten.powerGradient p (stationarityPair (cyclicReference p tau) (projectionPrev i) m /
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair (cyclicReference p tau) (projectionPrev i))) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
