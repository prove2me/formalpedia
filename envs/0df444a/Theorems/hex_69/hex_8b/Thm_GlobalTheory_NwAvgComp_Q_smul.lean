-- Prove2me | Theorems.hex_69.hex_8b.Thm_GlobalTheory_NwAvgComp_Q_smul
-- name    : GlobalTheory.NwAvgComp.Q.smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T12:23:09.170778+00:00
-- url     : https://prove2.me/theorems/698b1d5d-c64e-5437-80f7-cd789dbc5d3d
-- title:
--   Q: smul
-- statement:
--   The Q construction uses the smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedPlaneSecondForm.lean#L91-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedPlaneSecondForm.lean#L91-L95

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModels
import Definitions.hex_70.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairConverse
import Definitions.hex_e7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicStoneVonNeumannLagrangianUniquenessStatement
import Definitions.hex_27.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterMultiplicativeStabilizerStatement
import Definitions.hex_85.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSkewComplement
import Definitions.hex_8c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticIsotropicPlaneVanishesAdelicStatement
import Definitions.hex_12.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticIsotropicEmbeddedVanishesAdelicStatement
import Definitions.hex_62.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormRestrictedPlaneStatement
import Definitions.hex_96.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianDimensionBoundStatement
import Definitions.hex_21.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalModelCoordinatesStatement
import Definitions.hex_f6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLagrangianSubspaceExistsStatement
import Definitions.hex_c3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewDeterminantNeZeroFirstSpaceStatement
import Definitions.hex_1d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticInjectivePlaneCoordinates
import Definitions.hex_a6.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneDecompositionOfPair
import Definitions.hex_b5.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneThetaIntegralStatement
import Definitions.hex_8e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneSecondForm
import Theorems.hex_67.hex_e8.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_smul
import Theorems.hex_6d.hex_12.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_smul
import Theorems.hex_b0.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_smul
import Theorems.hex_94.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_smul
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_b6.hex_bc.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_smul
import Theorems.hex_e2.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_smul
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_6d.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_smul
import Theorems.hex_5f.hex_1e.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_smul
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_b9.hex_8d.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_smul
import Theorems.hex_ba.hex_75.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_smul
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_AdelicU_IsRestrictedProd_smul
import Theorems.hex_2e.hex_18.Thm_GlobalTheory_Eis_CosetConv_smul
import Theorems.hex_f8.hex_6f.Thm_GlobalTheory_EvTame_HasTameExp_smul
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_68.hex_12.Thm_GlobalTheory_Orb_HasOrbInt_smul
import Theorems.hex_0a.hex_b7.Thm_GlobalTheory_Per_IsFact_smul
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_RestrMeas_IsCylProd_smul
import Theorems.hex_6b.hex_8a.Thm_GlobalTheory_RestrMeas_IsHaarProd_smul
import Theorems.hex_fa.hex_91.Thm_GlobalTheory_Size_RapidDecSm_smul
import Theorems.hex_64.hex_3a.Thm_GlobalTheory_UnitarySwap_SelfDual_smul
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.NwAvgComp
open GlobalTheory.MixedLagr (IsMixed lagr hat)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d d₁ d₂ : ℕ} {X : Spc F E n} {W : Spc F E d} {W₁ : Spc F E d₁} {V₁ : Spc F E d₂}

theorem GlobalTheory.NwAvgComp.Q.smul {M₂ : Model σ V₁ W₁} {H : Plane E n d₂} {H' : Plane E d d₁} {m : Matrix (Fin n) (Fin d) (AE F E)}
    (h : Q M₂ H H' m) (t : AF F) : Q M₂ H H' (t • m) := by sorry
