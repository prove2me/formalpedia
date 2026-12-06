-- Prove2me | Theorems.hex_69.hex_6f.Thm_GlobalTheory_CompanionTheory_Ar_Sl_IntTors_core
-- name    : GlobalTheory.CompanionTheory.Ar.Sl.IntTors.core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:10:03.357483+00:00
-- url     : https://prove2.me/theorems/696f9a21-842c-5cf6-b5ad-a9c07e1eb2c0
-- title:
--   Int Tors: core
-- statement:
--   The Int Tors construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorsionValueIntegral.lean#L425-L510
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorsionValueIntegral.lean#L425-L510

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_65.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsWeightZeroSectionUnitIntegralTorsionPoint
import Definitions.hex_96.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisAtTraitVsGenericBasis
import Definitions.hex_ed.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsLocalExtension
import Definitions.hex_96.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsUUOver
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_6c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTorsClosed
import Definitions.hex_d4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCompleteDVRCompletionIntegralIff
import Definitions.hex_ae.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsTorsFrameOfSymLift
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_ee.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNormalisedMulPullIsoOrigin
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UtestGeomNonempty
import Definitions.hex_d2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelTraitExtensionPolarisedFlatBundleIso
import Definitions.hex_96.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniformisedChartAfterValuationRingExt
import Definitions.hex_5d.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValExt
import Definitions.hex_e7.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueIntegral
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_JetSer_IntTrans_core
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_35.hex_be.Thm_GlobalTheory_UT_MixedConv_core
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_d4.hex_4f.Thm_GlobalTheory_UU_SpecialPairing_core
import Theorems.hex_b5.hex_d0.Thm_GlobalTheory_UU_SymSec_core
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.IntTors
open IsLocalRing GlobalTheory.UT GlobalTheory.LN GlobalTheory.OneBasis

theorem GlobalTheory.CompanionTheory.Ar.Sl.IntTors.core {Z : Scheme.{0}} {G₀ : Over Z} [GrpObj G₀] [IsCommMonObj G₀] (P₀ : RigLB G₀) (s₀ : H0 P₀.L 1)
    (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CharZero V]
    (hc : IsAdicComplete (maximalIdeal V) V) (ϖ : V) (hϖ : Irreducible ϖ) (D : DegData V (maximalIdeal V))
    (Q : D.toPre.X → ℤ) (hQ : QForm.IsQ D.toPre ϖ Q) (F : Type) [Field F] [IsAlgClosed F]
    [Algebra (FractionRing V) F] (v : AddValuation F (WithTop ℚ)) (hv : ValOver ϖ F v)
    (A : PolAV (Sp (FractionRing V))) (G : Over (Sp V)) [GrpObj G] [IsCommMonObj G] (hG : IsSemiAbelian G)
    (U : Unif (maximalIdeal V) D A G) (χ : Sp V ⟶ Z) (Φ : G.left ⟶ G₀.left) (ω : LB.Iso U.LG.L (P₀.L.pull Φ))
    (hRP : RigPull G G₀ χ Φ ω U.LG.rig P₀.rig) {b : Sp F ⟶ Z} (hb : b = jFK (R := V) F ≫ jK V ≫ χ)
    (y : Over.mk b ⟶ G₀) (N : ℕ) (T : F) (h : TorsVal P₀ s₀ y N T) : 0 ≤ v T := by sorry
