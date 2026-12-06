-- Prove2me | Theorems.hex_51.hex_d2.Thm_GlobalTheory_Ex_Trait_hasArcData_at_trait
-- name    : GlobalTheory.Ex.Trait.hasArcData_at_trait
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:07:09.330552+00:00
-- url     : https://prove2.me/theorems/51d261fa-b7af-5b43-9cfc-3fff5eff0e53
-- title:
--   Trait: has Arc Data at trait
-- statement:
--   The Trait construction uses the has Arc Data at trait property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/AdmissibleBaseOfCompleteDvr.lean#L190-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/AdmissibleBaseOfCompleteDvr.lean#L190-L257

import Mathlib
import Definitions.hex_6d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RatTors
import Definitions.hex_47.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteIsAlgClosedCExt
import Definitions.hex_52.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionCoordinatesEqDegenerationSeriesStatement
import Definitions.hex_34.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModuliModelUltrametricPointsStatement
import Definitions.hex_67.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LiftValuationIntegralNormStatement
import Definitions.hex_fb.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValuesStatement
import Definitions.hex_52.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespondStatement
import Definitions.hex_66.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionIsoOfLinearUniformisationTripleStatement
import Definitions.hex_59.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRigidifiedIso
import Definitions.hex_fc.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamilyFibreEqUniformisedPullbackGenericFibreStatement
import Definitions.hex_40.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLinearUniformisationBaseChangeAdmissibleStatement
import Definitions.hex_71.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDVRExtensionTorsionRationalStatement
import Definitions.hex_fe.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolarisedAVIsoDescendsOfRationalThreeTorsionStatement
import Definitions.hex_bf.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsomorphismValuesCocycleEqBundleIsoValueStatement
import Definitions.hex_35.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuesIsoCommActionAbelianPartTorsionStatement
import Definitions.hex_5f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolarizedAbelianPullbackLineBundleStatement
import Definitions.hex_c7.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelIsoOfValuedAgreementOverFieldStatement
import Definitions.hex_a8.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistedLabelsMatchOfLevelGeFourStatement
import Definitions.hex_fa.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistedLabelsAllLevelsOfFourLeStatement
import Definitions.hex_f1.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LevelConditionValuedFieldTwistedUniformisationStatement
import Definitions.hex_07.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LevelConditionOfOneAlgClosedFieldStatement
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_46.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AdmissibleBaseOfCompleteDvr
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Trait
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Trait
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l}

theorem GlobalTheory.Ex.Trait.hasArcData_at_trait : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → AllA fun {E} _ _ _ {H} {D} {l} {Xo} {c} {W₀} Y {O'} _ _ {b} a => ∀ (R₁ : Type) [CommRing R₁] [IsDomain R₁] (g : PowerSeries O' →+* R₁) (y₁ : Sp (FractionRing R₁) ⟶ Xo.XF c), Function.Injective g → g.Finite → IsIntegrallyClosed R₁ → RealAt Y a g y₁ → y₁ ≫ Y.j ≫ Y.s = jK R₁ ≫ spMap g ≫ spMap (PowerSeries.C (R := O')) ≫ spMap b → ∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W], GlobalTheory.LN.CDvr W → ∀ (φ : R₁ →+* W) (gam : FractionRing R₁ →+* FractionRing W), (∀ r, gam (algebraMap R₁ _ r) = algebraMap W _ (φ r)) → ∀ χ : Sp W ⟶ Y.X, spMap gam ≫ y₁ ≫ Y.j = jK W ≫ χ → ¬ IsUnit (φ (g PowerSeries.X)) → ∃ (W' : Type) (_ : CommRing W') (_ : IsDomain W') (_ : IsLocalRing W') (io : W →+* W'), GlobalTheory.LN.CDvr W' ∧ Function.Injective io ∧ io.Finite ∧ Y.HasArcData a (IsLocalRing.maximalIdeal W') (io.comp (φ.comp (g.comp (PowerSeries.C (R := O'))))) (io (φ (g PowerSeries.X))) (spMap io ≫ χ) := by sorry
