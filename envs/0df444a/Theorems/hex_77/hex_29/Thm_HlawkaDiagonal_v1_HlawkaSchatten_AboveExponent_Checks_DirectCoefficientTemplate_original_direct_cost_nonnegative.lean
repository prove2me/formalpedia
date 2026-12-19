-- Prove2me | Theorems.hex_77.hex_29.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectCoefficientTemplate_original_direct_cost_nonnegative
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate.original_direct_cost_nonnegative
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T23:56:43.66007+00:00
-- url     : https://prove2.me/theorems/7729accd-9a52-529e-8330-805a0c401e2d
-- title:
--   original_direct_cost_nonnegative
-- statement:
--   The unchanged pinned theorem HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate.original_direct_cost_nonnegative. Unexported helpers remain inside this solution.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/DirectComparison.lean; Git blob 7eddeb435ac0bf55f0b55e8505a2e9cb238c8141; source SHA-256 82cd76905cf3037172ae50dadc1a6e8844055133b0030e95a2a6a247cf974589; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declarations with audited helpers private; mechanical namespace/import/public-data qualification only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_ef.hex_e5.Def_HlawkaDiagonal_v1_ChordMoments
import Definitions.hex_0e.hex_e2.Def_HlawkaDiagonal_v1_Data_AboveExponent_Calculus_PowerRemainder
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_d0.hex_50.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectAllocation
import Definitions.hex_06.hex_5d.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectCoefficientFrame
import Definitions.hex_7e.hex_ce.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectCoefficientMathematics
import Definitions.hex_13.hex_d3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectCoefficientTemplateV2
import Definitions.hex_7a.hex_dc.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectUniformCurvature
import Definitions.hex_d0.hex_83.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointNormalizedValues541
import Definitions.hex_a6.hex_67.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_NormalizedModelFrameV2_BoundsAt
import Definitions.hex_a3.hex_a7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_SourceTemplateDefinitions
import Definitions.hex_33.hex_51.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_Costs
import Definitions.hex_e4.hex_80.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_CyclicCoordinates
import Definitions.hex_1c.hex_f7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairBase
import Definitions.hex_80.hex_74.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairChart
import Definitions.hex_55.hex_83.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairKernelFunction
import Definitions.hex_41.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairResponse
import Definitions.hex_eb.hex_37.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairVectors
import Definitions.hex_7d.hex_3c.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_PairChart
import Definitions.hex_ac.hex_54.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_ReferencePairBinding
import Definitions.hex_c4.hex_ec.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_ReferenceUnit
import Definitions.hex_e8.hex_d7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_Reflection
import Definitions.hex_73.hex_e6.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_SkewSupport
import Definitions.hex_8a.hex_4a.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_SmallPairUnitPhysical
import Definitions.hex_89.hex_6e.Def_HlawkaDiagonal_v1_Data_AboveExponent_Cyclic_ReferenceData
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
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
import Theorems.hex_48.hex_91.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_abs_rpow_eq_linear_add_powerRemainder
import Theorems.hex_00.hex_c7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_continuous_powerRemainder
import Theorems.hex_a7.hex_4e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_hasDerivAt_signedChordMoment
import Theorems.hex_da.hex_c4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_integral_sign_change_antitone
import Theorems.hex_98.hex_24.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_integral_sign_change_monotone
import Theorems.hex_0b.hex_d5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ArithmeticGraph_checked_guard_lower
import Theorems.hex_23.hex_5f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectCoefficientTemplate_direct_guard_value
import Theorems.hex_dc.hex_3a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectCoefficientTemplate_direct_values_enclosed
import Theorems.hex_db.hex_7d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectCoefficientTemplate_model_749
import Theorems.hex_2a.hex_ce.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectCoefficientTemplate_model_752
import Theorems.hex_af.hex_40.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectCoefficientTemplate_model_753
import Theorems.hex_77.hex_c3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_EndpointNormalizedModel541_normalized_model
import Theorems.hex_b9.hex_59.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_NormalizedModelFrame_boundsAt_take
import Theorems.hex_98.hex_77.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_NormalizedModelFrame_contains_at
import Theorems.hex_83.hex_86.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_base_102
import Theorems.hex_71.hex_b4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_base_11
import Theorems.hex_f3.hex_b1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_base_22
import Theorems.hex_3a.hex_9e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_base_47
import Theorems.hex_7c.hex_73.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_base_56
import Theorems.hex_15.hex_50.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_cyclic_coordinate_quadratic
import Theorems.hex_2c.hex_68.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_comparison_energy_coupling
import Theorems.hex_a8.hex_2f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_cyclicCoordinates_powerSum
import Theorems.hex_62.hex_f4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_cyclicCoordinates_smul
import Theorems.hex_73.hex_e2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_cyclicCoordinates_support
import Theorems.hex_cf.hex_f2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_cyclicReference_norms
import Theorems.hex_ee.hex_70.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_largePairReference_norm
import Theorems.hex_6d.hex_e2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normSupportDefect_nonneg
import Theorems.hex_43.hex_08.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normSupportDefect_of_unit_smul
import Theorems.hex_a8.hex_7d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normSupportDefect_unit_large_pair_sq_le
import Theorems.hex_97.hex_fc.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normSupportDefect_unit_small_pair_sq_le
import Theorems.hex_4f.hex_a6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normalized_pair_cyclic_coordinates
import Theorems.hex_48.hex_7a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normalized_reference_pair_length
import Theorems.hex_8a.hex_ba.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normalized_reference_pair_rows
import Theorems.hex_d5.hex_bb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normalized_reference_rows
import Theorems.hex_ae.hex_8f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normalized_reference_total
import Theorems.hex_64.hex_3c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_physical_curvature_length_transfer
import Theorems.hex_d3.hex_fa.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_positiveReferenceUnit_data
import Theorems.hex_d1.hex_c0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_projected_physical_energy
import Theorems.hex_82.hex_ed.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_reflectCoordinate_powerSum
import Theorems.hex_08.hex_b2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_reflectCoordinate_smul
import Theorems.hex_51.hex_65.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_reflectCoordinate_support
import Theorems.hex_da.hex_c5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_skewPowerRemainder_integral
import Theorems.hex_c3.hex_0c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_skewPowerRemainder_scale
import Theorems.hex_59.hex_77.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_skewPowerRemainder_zero_left
import Theorems.hex_27.hex_1e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sum_skewPowerRemainder_eq_unitDefects
import Theorems.hex_2c.hex_42.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_totalReferenceUnit_data
import Theorems.hex_99.hex_f6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_rpow
import Theorems.hex_10.hex_01.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_smul

namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate.original_direct_cost_nonnegative {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu V : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true)
    (hbase : ∀ g ∈ ([⟨27,11⟩,⟨34,22⟩,⟨29,47⟩] : List NamedGuard), g ∈ guards)
    (hscalar0 : ∀ g ∈ ([⟨12,128⟩,⟨11,140⟩,⟨10,149⟩] : List NamedGuard), g ∈ guards)
    (hscalar1 : ∀ g ∈ ([⟨12,380⟩,⟨11,392⟩,⟨10,401⟩] : List NamedGuard), g ∈ guards)
    (hscalar2 : ∀ g ∈ ([⟨12,626⟩,⟨11,633⟩,⟨10,642⟩] : List NamedGuard), g ∈ guards)
    (hcommon : ∀ g ∈ ([⟨22,749⟩,⟨23,752⟩,⟨24,753⟩] : List NamedGuard), g ∈ guards)
    (hfloor : (3 : ℝ) ≤ lo (actualBounds nodes) 0)
    (hD0 : 1/directDiagonal (actualBounds nodes)+(hi (actualBounds nodes) 1)^2/
      (2*directOther (actualBounds nodes)) ≤ (Dq : ℝ))
    (hM : 0 < directFixedM (actualBounds nodes) Dq)
    (hp : (27/10 : ℝ) ≤ p) (hpU : p ≤ (17/4 : ℝ)) (ht : tau ∈ Ioo (7/10 : ℝ) 1)
    (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1) (htheta : 0 < (thetaQ : ℝ))
    (hVlow : (17/25 : ℝ) ≤ V) (hVupper : V ≤ (7/10 : ℝ))
    (hsmallDomain : (2 : ℝ)^(1/p)*(normalizedModel p tau 0).r ≤ (3/10 : ℝ)/largePairB p (3/10))
    (hsmallPay : smallPairCoefficient p (normalizedModel p tau 0).r (normalizedModel p tau 0).C (3/10)/
      (normalizedModel p tau 0).PStar ≤ 4*(thetaQ : ℝ)*directFixedZ (actualBounds nodes) Dq)
    (hlargePay : max (largePairK1 p (normalizedModel p tau 0).r (normalizedModel p tau 0).C
      ((2 : ℝ)^(1/p)) (3/10)) (largePairK1 p (normalizedModel p tau 0).r (normalizedModel p tau 0).C
        ((2 : ℝ)^(1/p)) V)/(normalizedModel p tau 0).PStar ≤
          4*(thetaQ : ℝ)*directFixedZ (actualBounds nodes) Dq)
    (hR : 0 < largePairR p (normalizedModel p tau 0).r (normalizedModel p tau 0).C ((2 : ℝ)^(1/p)) (3/10))
    (hd : 0 < largePairD p (normalizedModel p tau 0).r ((2 : ℝ)^(1/p)) (3/10))
    (hG : 2*(normalizedModel p tau 0).r^(p-1) ≤
      (2 : ℝ)^(1/p)*(normalizedModel p tau 0).C*(3/10 : ℝ)^(p-1))
    (hL : largePairL p (normalizedModel p tau 0).r ((2 : ℝ)^(1/p)) (3/10) ≤ 11*(p-2)/20)
    (X : SharpTriple p) (hN : ∀ i, (19/50 : ℝ) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m) (hhead : ∀ i, 0 < stationarityPair X.inputs i i)
    (hTV : ∀ i, pairOffNorm p (cyclicCoordinates i
      (fun m => stationarityPair X.inputs i m/_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X.inputs i))) ≤ V) :
    0 ≤ comparisonForwardCost p mu X (cyclicReference p tau)-
      (thetaQ : ℝ)*comparisonReverseCost p mu X (cyclicReference p tau) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
