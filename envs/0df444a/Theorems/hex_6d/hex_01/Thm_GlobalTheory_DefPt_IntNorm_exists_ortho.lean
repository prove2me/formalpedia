-- Prove2me | Theorems.hex_6d.hex_01.Thm_GlobalTheory_DefPt_IntNorm_exists_ortho
-- name    : GlobalTheory.DefPt.IntNorm.exists_ortho
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T18:54:23.828767+00:00
-- url     : https://prove2.me/theorems/6d01b3a9-7c51-522a-ba0d-19095ac5bba1
-- title:
--   Int Norm: exists ortho
-- statement:
--   The Int Norm construction uses the exists ortho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCoordinatesFormsAndFibreNormBound.lean#L190-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCoordinatesFormsAndFibreNormBound.lean#L190-L267

import Mathlib
import Definitions.hex_f4.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EigLatLe
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_21.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylTensorEvaluationTranslateKronecker
import Definitions.hex_b4.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulNormDualWeylTensorEvaluationLeFibreNormStatement
import Definitions.hex_65.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MetricDataUnique
import Definitions.hex_24.hex_70.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MetricChangeOfFrame
import Definitions.hex_84.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsMetricConjugateFramedPoint
import Definitions.hex_63.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_UnifMetricScalar
import Definitions.hex_13.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CuspFormBoundedBySupNormAtGoodEmbeddingAllEmbedd
import Definitions.hex_f4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFrameChangeByMatrices
import Definitions.hex_93.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeExistsUniqueOfSamePoint
import Definitions.hex_30.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeByMatricesReflAndComp
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_f5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PointwiseNormSectionEqFlagDomainNorm
import Definitions.hex_0f.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RecordAtOfIsArcFr
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_68.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceBoundSplitOfIntegral
import Definitions.hex_d3.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SupAtUnit
import Definitions.hex_c3.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalFlagTranslateHolds
import Definitions.hex_bc.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthogonalFrameDomain
import Definitions.hex_02.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCoordinatesFormsAndFibreNormBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefPt GlobalTheory.DefPt.IntNorm
open CategoryTheory NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.DefPt ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix Classical
open GlobalTheory.Frames GlobalTheory.LamT
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.DefPt.IntNorm.exists_ortho {σ : c.F →+* ℂ} {r : ℕ} {U : Unf Xo c σ r} {ξ : ℝ} (hσ : GoodEmb c σ) (hU : IsUnf U)
    (hξ : ∀ k (τ : E →+* ℂ), ‖τ (U.X k).ξ0‖ = ξ) (hpq : 1 ≤ Dw.p + Dw.q) {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} (hd : Dom a n)
    {f : Rul Xo c} (hf : f ∈ sec Xo c a n) (k : U.Comp) (x : (U.X k).dom) :
    ∃ y : FrPt Xo c (CAt σ), y.x = (U.un k x).x ∧ IsMetric y 1 (fun _ => 1) ∧
      homN U ξ (wtZ a n) f ⟨k, x.1⟩ = cabs (evR Xo c f y) := by sorry
