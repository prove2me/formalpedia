-- Prove2me | Theorems.hex_a8.hex_7d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normSupportDefect_unit_large_pair_sq_le
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.normSupportDefect_unit_large_pair_sq_le
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T22:33:16.057117+00:00
-- url     : https://prove2.me/theorems/a87d0ccc-2bc5-5c9f-8f16-cca4c9428cc3
-- title:
--   normSupportDefect_unit_large_pair_sq_le
-- statement:
--   The unchanged pinned theorem HlawkaSchatten.AboveExponent.normSupportDefect_unit_large_pair_sq_le. Unexported helpers remain inside this solution.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Comparison/LargePairUnitPhysical.lean; Git blob 3d9e4acf74314e9abff62e2ee067ad4eaad6ffb5; source SHA-256 070d83ffb4df3a4e459e9fa2b17d97e794a6ac9f070e29e714c3f08f637e9584; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declarations with audited helpers private; mechanical namespace/import/public-data qualification only.

import Definitions.hex_33.hex_51.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_Costs
import Definitions.hex_1c.hex_f7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairBase
import Definitions.hex_80.hex_74.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairChart
import Definitions.hex_55.hex_83.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairKernelFunction
import Definitions.hex_41.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairResponse
import Definitions.hex_eb.hex_37.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairVectors
import Definitions.hex_7d.hex_3c.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_PairChart
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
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
import Theorems.hex_5f.hex_be.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_le_max_endpoints_of_critical_second_positive
import Theorems.hex_0d.hex_81.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_largePairB_pos
import Theorems.hex_0e.hex_90.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_largePairB_rpow
import Theorems.hex_7f.hex_7a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_largePairB_tangent
import Theorems.hex_ee.hex_70.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_largePairReference_norm
import Theorems.hex_c4.hex_e0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_largePair_base_pos
import Theorems.hex_6c.hex_15.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_largePair_fixed_power_bounds
import Theorems.hex_ab.hex_a2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normSupportDefect_pos_smul
import Theorems.hex_23.hex_f0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_pairOffNorm_rpow
import Theorems.hex_bb.hex_c4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_unit_pair_chart_data
import Theorems.hex_f6.hex_bd.Thm_HlawkaDiagonal_v1_HlawkaSchatten_powerGradient_mul_of_pos
import Theorems.hex_a8.hex_26.Thm_HlawkaSchatten_powerGradient_mul_self

namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff
open HlawkaDiagonal_v1.HlawkaSchatten
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.normSupportDefect_unit_large_pair_sq_le {p r C V n m : ℝ}
    (hp : (27/10 : ℝ) ≤ p) (hpU : p ≤ 17/4) (hr : 0 < r) (hrU : r < 3/20)
    (hCeq : C = (1+2*r^p)^(-1/p)) (hV : (17/25 : ℝ) ≤ V) (hVU : V ≤ 7/10)
    (hRQ : 0 < largePairR p r C ((2 : ℝ)^(1/p)) (3/10))
    (hdQ : 0 < largePairD p r ((2 : ℝ)^(1/p)) (3/10))
    (hguard : 2*r^(p-1) ≤ (2 : ℝ)^(1/p)*C*(3/10 : ℝ)^(p-1))
    (hLU : largePairL p r ((2 : ℝ)^(1/p)) (3/10) ≤ 11*(p-2)/20)
    (v : Fin 3 → ℝ) (hv : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p v = 1) (hb : 0 < v 0)
    (hTQ : (3/10 : ℝ) ≤ pairOffNorm p v) (hTV : pairOffNorm p v ≤ V)
    (hn : 0 < n) (hm : 0 < m) :
    normSupportDefect p (n • v) (m • largePairReference r C)^2 ≤
      (max (largePairK1 p r C ((2 : ℝ)^(1/p)) (3/10))
        (largePairK1 p r C ((2 : ℝ)^(1/p)) V)/m)*
      normSupportDefect p (m • largePairReference r C) (n • v)*
        ((n*(v 1-r*v 0))^2+(n*(v 2-r*v 0))^2) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
