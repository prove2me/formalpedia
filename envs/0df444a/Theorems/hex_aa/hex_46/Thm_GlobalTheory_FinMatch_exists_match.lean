-- Prove2me | Theorems.hex_aa.hex_46.Thm_GlobalTheory_FinMatch_exists_match
-- name    : GlobalTheory.FinMatch.exists_match
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T00:06:04.977991+00:00
-- url     : https://prove2.me/theorems/aa46c2a6-9387-554d-be50-6f45b3f1e2a6
-- title:
--   Fin Match: exists match
-- statement:
--   The Fin Match construction uses the exists match property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareTowerFiniteFrame.lean#L218-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareTowerFiniteFrame.lean#L218-L337

import Mathlib
import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_43.hex_44.Def_Development_AutomorphicArithmetic_LocalEmbeddings_FinMatchDefs
import Definitions.hex_66.hex_d6.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsThOEqOfIsLatVacThetaFun
import Definitions.hex_89.hex_43.Def_Development_AutomorphicArithmetic_DivisorFrames_IsSBHalfThetaFunOfHalfIdempotentPlaces
import Definitions.hex_1a.hex_53.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsGlStdFstEqProductLocal
import Definitions.hex_9f.hex_e6.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsGlStdSndEqProductLocal
import Definitions.hex_df.hex_be.Def_Development_AutomorphicArithmetic_DivisorFrames_BigPStdSchwartzTranslateEqSmallPOfIsUnif
import Definitions.hex_8b.hex_ce.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsPolynomialOfIsFinFThetaLiftPureTensor
import Definitions.hex_c0.hex_db.Def_Development_AutomorphicArithmetic_DivisorFrames_IdempotentSumFixesIffHalfEl
import Definitions.hex_f6.hex_26.Def_Development_AutomorphicArithmetic_DivisorFrames_StdAStdBMemSchwartzBruhat
import Definitions.hex_53.hex_b7.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsLatticeThetaDataOfRamificationPlacesCMDatu
import Definitions.hex_34.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterComponentSmoothUnitaryConductStatement
import Definitions.hex_3b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartFrSgnFalseRigFr
import Definitions.hex_7a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridSquareInfinityExponentGapLargeGridsStatement
import Definitions.hex_8f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerStageFinitePlacesUnramifiedOrSplit
import Definitions.hex_3b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRtensOp
import Definitions.hex_88.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockAlgebraicThetaVectorsStableFiniteAdelesLieStatement
import Definitions.hex_0b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawFramesWeilEquivalenceStatement
import Definitions.hex_1e.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilIntertwiningValueStatement
import Definitions.hex_37.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilLocalFactorEqStatement
import Definitions.hex_74.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilArchimedeanFactorStatement
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilUnramifiedFactorStatement
import Definitions.hex_40.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilGlobalFactorStatement
import Definitions.hex_11.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilZetaFactor
import Definitions.hex_cb.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilZetaArchimedeanStatement
import Definitions.hex_17.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTowerFiniteFrame
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_dc.hex_e6.Thm_GlobalTheory_AnValPh1_hX
import Theorems.hex_5f.hex_a8.Thm_GlobalTheory_CharAgree_exists_match
import Theorems.hex_e1.hex_be.Thm_GlobalTheory_DimPartsCompare_exists_match
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_dd.hex_ab.Thm_GlobalTheory_LevelCusp_exists_match
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_4a.hex_5f.Thm_GlobalTheory_SkewLat_DualPair_hX
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_17.hex_44.Thm_P2M_GlobalTheory_SplitFlip_exists_comb_isPrimFrame__c8dbd02932bd
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_b1.hex_32.Thm_P2M_PI_UnitaryGroupMassFormula_TayInvPow_main__b5d589cc85a4
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_e6.hex_87.Thm_P2M_UpperTheory_Reformulated_B_CommonEigenvectorInInvariantSubmodule_exists_common_eigenvector__427db1b2b1fd
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_02.hex_5c.Thm_P2M_UpperTheory_Reformulated_B_DoubleSumDiagonalOffDiagonal_main__4b070f59598e
import Theorems.hex_e2.hex_e7.Thm_P2M_UpperTheory_Reformulated_B_ExistsValuationSubLeOne_exists_valuation_sub_le_one__2c694883c8a0
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_d3.hex_19.Thm_P2M_UpperTheory_Reformulated_B_NormLeOneOfMonicRoot_norm_le_one_of_monic_root__86b9da74710a
import Theorems.hex_54.hex_61.Thm_P2M_UpperTheory_Reformulated_B_OneParameterGroupDifferentiableAtZero_main__3d69916e5d32
import Theorems.hex_5f.hex_8a.Thm_P2M_UpperTheory_Reformulated_B_Qe24_spanS_induction__ec3676585f64
import Theorems.hex_a7.hex_f0.Thm_P2M_UpperTheory_Reformulated_B_Qe29_aux3__d512ddf68d0d
import Theorems.hex_72.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_Qe29_isotypic_stable_gl_operator__5e779e4dc8f2
import Theorems.hex_ae.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qf21_degLE_sum__6ee0aca4d412
import Theorems.hex_3e.hex_6a.Thm_P2M_UpperTheory_Reformulated_B_Qf22_biHom_sum__dada144c4504
import Theorems.hex_34.hex_5a.Thm_P2M_UpperTheory_Reformulated_B_Qf30_aux3__19f76c723558
import Theorems.hex_c0.hex_6b.Thm_P2M_UpperTheory_Reformulated_B_Qf30_isotypic_stable_under_operators__671215eaa027
import Theorems.hex_de.hex_4a.Thm_P2M_UpperTheory_Reformulated_B_Qf7_aux2__61345cdc13ec
import Theorems.hex_7e.hex_33.Thm_P2M_UpperTheory_Reformulated_B_Qf7_weight_components_mem_invariant__b20c2af41533
import Theorems.hex_67.hex_4b.Thm_P2M_UpperTheory_Reformulated_B_Qh21_upU_mul__b87a6771494e
import Theorems.hex_3b.hex_84.Thm_P2M_UpperTheory_Reformulated_B_Qh28_aux3__7424f9eac492
import Theorems.hex_f0.hex_fd.Thm_P2M_UpperTheory_Reformulated_B_Qh28_isotypic_stable_operator__eba46ace8303
import Theorems.hex_cb.hex_f6.Thm_P2M_UpperTheory_Reformulated_B_Qh34_aux1__94f92b22043b
import Theorems.hex_d9.hex_12.Thm_P2M_UpperTheory_Reformulated_B_Qh34_aux2__09dfafc3a222
import Theorems.hex_fd.hex_39.Thm_P2M_UpperTheory_Reformulated_B_Qh34_infiniteTrace_algebraMap__e3e49869e150
import Theorems.hex_86.hex_b0.Thm_P2M_UpperTheory_Reformulated_B_Qi22_homW_prod__0e07eaea3260
import Theorems.hex_bf.hex_f4.Thm_P2M_UpperTheory_Reformulated_B_Qi25_sum__8f7927b3f793
import Theorems.hex_64.hex_82.Thm_P2M_UpperTheory_Reformulated_B_Qi39_det_norm_le__ef491038fe38
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_35.hex_4e.Thm_P2M_UpperTheory_Reformulated_B_Qk29_wtGe_prod__77285e911b46
import Theorems.hex_28.hex_99.Thm_P2M_UpperTheory_Reformulated_B_Qk30_aux3__df6134d3b073
import Theorems.hex_9d.hex_d9.Thm_P2M_UpperTheory_Reformulated_B_Qk30_hwv_lowering_span_lower__82e8da0c3531
import Theorems.hex_dc.hex_95.Thm_P2M_UpperTheory_Reformulated_B_RightCosetSpaceCompact_exists_isCompact_subset_mk_image__602cb71fd151
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_6e.hex_e3.Thm_P2M_coeffInversePowerFacts__edc161e1953a
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinMatch
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints GlobalTheory.Grid GlobalTheory.ChainFr GlobalTheory.SquareComm GlobalTheory.FinMatch
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model piW chrW unifAt latAtV At SInf)
open GlobalTheory.TripleRead (thO ptO)
open GlobalTheory.AdelicU (evFin splitPrime)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
variable {D : D7}
set_option maxHeartbeats 1000000

theorem GlobalTheory.FinMatch.exists_match (hP : GlobalTheory.FunPr.Hypotheses₂) (hLM : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.LocalMatching) {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
    (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) {T : Type} {A A' WW : HSp D} (X : Tri T A A' WW)
    {α β : T → ((AE D)ˣ →* Circle)} {νH : T → Formalism.L2.Host.HChar D.host.E} {S : T → Finset (HeightOneSpectrum (𝓞 D.host.E))}
    (hX : X.Is ψ θ α β νH S) (t : T) (hT : IsTriple A A' WW (α t) (β t))
    (hram : ∀ v ε, IsPlaceIdem D v ε → ((∃ w ∈ S t, w.under (𝓞 D.host.F) = v) → ¬ GlobalTheory.WeilParts.UnramAt ε (α t / β t)) ∧
      ((∀ w ∈ S t, w.under (𝓞 D.host.F) ≠ v) → GlobalTheory.WeilParts.UnramAt ε (α t) ∧ GlobalTheory.WeilParts.UnramAt ε (β t)))
    (FA : Fr A) (FA' : Fr A') (FW : Fr WW) (hf : IsFinF ψ θ true FA FW (X.f t)) (hf' : IsFinF ψ θ false FA' FW (X.f' t)) :
    ∃ (Pi : ModuleCat.{0} ℂ) (rf : GA D WW → Module.End ℂ Pi)
      (rl : D.what₂.Tau → Matrix (Fin WW.rank) (Fin WW.rank) ℂ → Module.End ℂ Pi)
      (p : (WO A WW → ℂ) →ₗ[ℂ] Pi) (p' : (WO A' WW → ℂ) →ₗ[ℂ] Pi),
      IsMatch ψ θ FA FA' FW (α t) (β t) (X.ω t) (X.ω' t) Pi rf rl p p' ∧
      ∃ (P : PolF D WW.rank A.rank) (P' : PolF D WW.rank A'.rank) (κ : ℂ),
        p (fockF ψ θ true FA FW (X.f t) P) ≠ 0 ∧
        p (fockF ψ θ true FA FW (X.f t) P) = κ • p' (fockF ψ θ false FA' FW (X.f' t) P') := by sorry
