-- Prove2me | Theorems.hex_97.hex_fc.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normSupportDefect_unit_small_pair_sq_le
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.normSupportDefect_unit_small_pair_sq_le
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T22:33:19.044153+00:00
-- url     : https://prove2.me/theorems/97fc90c4-ca6c-5284-8636-2963031bc6d9
-- title:
--   normSupportDefect_unit_small_pair_sq_le
-- statement:
--   The unchanged pinned theorem HlawkaSchatten.AboveExponent.normSupportDefect_unit_small_pair_sq_le. Unexported helpers remain inside this solution.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Comparison/SmallPairUnitPhysical.lean; Git blob df14195918d2d9459d8194e0c644fa4cfb935759; source SHA-256 c89958bdcbe7c8a379c3fde797148967dfa586f9f4755f29c8c2a5575903cf54; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declarations with audited helpers private; mechanical namespace/import/public-data qualification only.

import Definitions.hex_0e.hex_e2.Def_HlawkaDiagonal_v1_Data_AboveExponent_Calculus_PowerRemainder
import Definitions.hex_33.hex_51.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_Costs
import Definitions.hex_1c.hex_f7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairBase
import Definitions.hex_eb.hex_37.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairVectors
import Definitions.hex_7d.hex_3c.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_PairChart
import Definitions.hex_73.hex_e6.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_SkewSupport
import Definitions.hex_8a.hex_4a.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_SmallPairUnitPhysical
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
import Theorems.hex_48.hex_91.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_abs_rpow_eq_linear_add_powerRemainder
import Theorems.hex_a2.hex_43.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_contDiff_two_abs_rpow
import Theorems.hex_fd.hex_7a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_hasDerivAt_normSlope_line
import Theorems.hex_65.hex_e7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_powerRemainder_nonneg
import Theorems.hex_3f.hex_e1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_powerRemainder_self
import Theorems.hex_a2.hex_22.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_taylor_one_integral
import Theorems.hex_10.hex_c9.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_normSlope_eq_unitGradient
import Theorems.hex_0d.hex_81.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_largePairB_pos
import Theorems.hex_0e.hex_90.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_largePairB_rpow
import Theorems.hex_ab.hex_a2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normSupportDefect_pos_smul
import Theorems.hex_23.hex_f0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_pairOffNorm_rpow
import Theorems.hex_da.hex_c5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_skewPowerRemainder_integral
import Theorems.hex_bb.hex_c4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_unit_pair_chart_data
import Theorems.hex_24.hex_3a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_hasDerivAt_lpNorm_line
import Theorems.hex_ad.hex_25.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_pos
import Theorems.hex_e2.hex_a7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_powerQuad_self
import Theorems.hex_42.hex_d5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_powerResidual_radial
import Theorems.hex_df.hex_3b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_powerSum_eq_lpNorm_rpow
import Theorems.hex_8d.hex_d0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_powerSum_pos
import Theorems.hex_bc.hex_f3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_powerSum_root_pred

namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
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
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.normSupportDefect_unit_small_pair_sq_le {p Q r C n m : ℝ}
    (hp : 2 < p) (hpU : p ≤ 17/4) (hQ : 0 < Q) (hQ1 : Q < 1) (hr : 0 ≤ r)
    (hC : 0 < C) (hn : 0 < n) (hm : 0 < m)
    (v : Fin 3 → ℝ) (hv : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p v = 1) (hb : 0 < v 0) (hTQ : pairOffNorm p v ≤ Q)
    (hguard : (2 : ℝ)^(1/p)*r ≤ Q/largePairB p Q) :
    normSupportDefect p (n • v) (m • largePairReference r C)^2 ≤
      (smallPairCoefficient p r C Q/m)*normSupportDefect p (m • largePairReference r C) (n • v)*
        ((n*(v 1-r*v 0))^2+(n*(v 2-r*v 0))^2) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
