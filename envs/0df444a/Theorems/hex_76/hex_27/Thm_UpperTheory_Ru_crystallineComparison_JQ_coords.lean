-- Prove2me | Theorems.hex_76.hex_27.Thm_UpperTheory_Ru_crystallineComparison_JQ_coords
-- name    : UpperTheory.Ru.crystallineComparison.JQ.coords
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T16:11:16.03724+00:00
-- url     : https://prove2.me/theorems/7627f2ae-432b-5699-b9c5-0b349b5ced3e
-- title:
--   JQ: coords
-- statement:
--   The JQ construction uses the coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/AdmissibleOfPiDecomposition.lean#L338-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/AdmissibleOfPiDecomposition.lean#L338-L357

import Definitions.hex_74.hex_bf.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_NilToPhiAlt
import Definitions.hex_37.hex_25.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_AdmissibleSequenceExact
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelOfMem
import Definitions.hex_65.hex_3f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_AdmissibleOfPiDecomposition
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c6.hex_68.Thm_Formalism_HermiteSiegelSlopes_baseChange
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_22.hex_02.Thm_Formalism_L2_SG_Pf_G2_coords
import Theorems.hex_c8.hex_c2.Thm_Formalism_L2_SG_Pf_RedBasicsPf_coords
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_2c.hex_31.Thm_GlobalTheory_DeRham_IsKSValue_baseChange
import Theorems.hex_f9.hex_96.Thm_GlobalTheory_DeRham_IsLieImage_baseChange
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_4d.hex_b7.Thm_GlobalTheory_FlagTan_IsDef_baseChange
import Theorems.hex_55.hex_08.Thm_GlobalTheory_FlagTan_IsJacOrd_baseChange
import Theorems.hex_bd.hex_4b.Thm_GlobalTheory_FlagTan_IsJacVal_baseChange
import Theorems.hex_88.hex_09.Thm_GlobalTheory_FlagTan_IsKS_baseChange
import Theorems.hex_6a.hex_0f.Thm_GlobalTheory_FlagTan_IsShift_baseChange
import Theorems.hex_56.hex_dd.Thm_GlobalTheory_FlagTan_IsTanFrame_baseChange
import Theorems.hex_28.hex_13.Thm_GlobalTheory_FlagTan_IsVert_baseChange
import Theorems.hex_83.hex_73.Thm_GlobalTheory_FlagTan_IsWedgeOrd_baseChange
import Theorems.hex_18.hex_95.Thm_GlobalTheory_FlagTan_IsWedgeVal_baseChange
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_96.hex_02.Thm_GlobalTheory_KeyFam_GeomInt_baseChange
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_4d.hex_64.Thm_GlobalTheory_KnownTwist_IsTranslate_baseChange
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_ca.hex_6c.Thm_GlobalTheory_Proof_TensorMapDescent_baseChange
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_69.hex_a1.Thm_GlobalTheory_QuadSymbol_baseChange
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_Reg_Reframe_baseChange
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.Pst TensorProduct Module Matrix
open UpperTheory.Gal.crystallineComparison UpperTheory.Ru.crystallineComparison GlobalTheory.CrysSubRep
open UpperTheory UpperTheory.Ru UpperTheory.Ru.crystallineComparison UpperTheory.Ru.crystallineComparison.JQ

theorem UpperTheory.Ru.crystallineComparison.JQ.coords {F A Γ G V : Type} [Field F] [Field A] [Algebra F A] [Group Γ] [Group G] [AddCommGroup V] [Module F V] [Module.Finite F V]
    (ρ : Representation F G V) (T : ℕ → End F V) (h : Γ → G) {a n : ℕ} (ϑ : ℕ → A) (r₀ : Γ → Matrix (Fin a) (Fin a) A)
    (b : (Fin a → A) →ₗ[A] A ⊗[F] V) (hb : Function.Injective b)
    (hg : ∀ g x, b (r₀ g *ᵥ x) = (ρ (h g)).baseChange A (b x))
    (hT : ∀ j ≤ n, ∀ x, (T j).baseChange A (b x) = ϑ j • b x) :
    ∃ (d : ℕ) (v : Basis (Fin d) F V) (M : Matrix (Fin d) (Fin a) A), Function.Injective M.mulVec ∧
      (∀ g, (LinearMap.toMatrix v v (ρ (h g))).map (algebraMap F A) * M = M * r₀ g) ∧
      ∀ j ≤ n, (LinearMap.toMatrix v v (T j)).map (algebraMap F A) * M = ϑ j • M := by sorry
