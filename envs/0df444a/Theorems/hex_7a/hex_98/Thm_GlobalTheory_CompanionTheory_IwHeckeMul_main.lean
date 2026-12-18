-- Prove2me | Theorems.hex_7a.hex_98.Thm_GlobalTheory_CompanionTheory_IwHeckeMul_main
-- name    : GlobalTheory.CompanionTheory.IwHeckeMul.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:21:08.363478+00:00
-- url     : https://prove2.me/theorems/7a98ec35-0bed-5db0-838a-f9c08f99bb1d
-- title:
--   Iw Hecke Mul: main
-- statement:
--   The Iw Hecke Mul construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriHeckeSumAdditive.lean#L191-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriHeckeSumAdditive.lean#L191-L204

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_93.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleCosetMultiplication
import Definitions.hex_bb.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactSupportDcos
import Definitions.hex_6d.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeAlgebraStructure
import Definitions.hex_35.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriHeckeSumAdditive
import Theorems.hex_23.hex_dc.Thm_CCRuleCW_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_b3.hex_d1.Thm_Formalism_DoubleCosetMeasures_P_GeneralLinearIntegersOpenCompact_conj_entry
import Theorems.hex_3b.hex_42.Thm_Formalism_FourierDecayAlt_P_A6x7_Hess_main
import Theorems.hex_1c.hex_2f.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_main
import Theorems.hex_08.hex_11.Thm_Formalism_FourierDecayAlt_P_A6x7_Osc_main
import Theorems.hex_0c.hex_46.Thm_Formalism_FourierDecayAlt_P_A6x7_admitted_main
import Theorems.hex_2b.hex_65.Thm_Formalism_FourierDecayAlt_P_CapelliWordSumExpansion_conj_entry
import Theorems.hex_1c.hex_03.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_main
import Theorems.hex_1d.hex_02.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Crit_main
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_06.hex_4c.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_main
import Theorems.hex_3c.hex_70.Thm_Formalism_FourierDecayAlt_P_ProductIntervalFrames_main
import Theorems.hex_9e.hex_1e.Thm_Formalism_FourierDecayAlt_Q_Adapted_main
import Theorems.hex_b1.hex_bf.Thm_Formalism_FourierDecayAlt_Q_RttLevelZero_main
import Theorems.hex_a5.hex_03.Thm_GlobalTheory_AbelianSumIdentityFirst_main
import Theorems.hex_99.hex_cc.Thm_GlobalTheory_BorelUMod_conj_entry
import Theorems.hex_c0.hex_27.Thm_GlobalTheory_BoxSlice_main
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_d3.hex_09.Thm_GlobalTheory_CharpolyDvd_main
import Theorems.hex_76.hex_1b.Thm_GlobalTheory_ClearDenominatorsIntegral_main
import Theorems.hex_3a.hex_ea.Thm_GlobalTheory_ClosedFibreTerm_main
import Theorems.hex_16.hex_9a.Thm_GlobalTheory_CompanionTheory_DcosProduct_conj_entry
import Theorems.hex_24.hex_c4.Thm_GlobalTheory_CompanionTheory_DcosProduct_inv_mul_mem_of_dc
import Theorems.hex_50.hex_bf.Thm_GlobalTheory_CompanionTheory_DcosProduct_mem_dc_mul
import Theorems.hex_6f.hex_27.Thm_GlobalTheory_CompanionTheory_DcosProduct_tdiag_add
import Theorems.hex_df.hex_27.Thm_GlobalTheory_CompanionTheory_UnitaryCorrection_main
import Theorems.hex_2f.hex_c5.Thm_GlobalTheory_ConjAtPlace_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_a7.hex_64.Thm_GlobalTheory_DeterminantSimpLemma_main
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_46.hex_4c.Thm_GlobalTheory_EtaChar_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_72.hex_a0.Thm_GlobalTheory_FrameBasic_main
import Theorems.hex_49.hex_cc.Thm_GlobalTheory_FramedForms_main
import Theorems.hex_7a.hex_d9.Thm_GlobalTheory_GermDiv_main
import Theorems.hex_3a.hex_33.Thm_GlobalTheory_HeisComb_main
import Theorems.hex_43.hex_2e.Thm_GlobalTheory_IntegerShiftSingle_main
import Theorems.hex_6d.hex_18.Thm_GlobalTheory_IntegralCoord_main
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_dd.hex_17.Thm_GlobalTheory_IntegralPi_main
import Theorems.hex_41.hex_b8.Thm_GlobalTheory_IntertwinerCoprimeCharpoly_main
import Theorems.hex_3e.hex_f8.Thm_GlobalTheory_IntertwiningOperators_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_61.hex_f6.Thm_GlobalTheory_IsotropicVectorExistence_main
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_44.hex_6c.Thm_GlobalTheory_JR_EtFacts_main
import Theorems.hex_36.hex_80.Thm_GlobalTheory_JR_Et_CharpolySep_main
import Theorems.hex_15.hex_d3.Thm_GlobalTheory_JR_Et_Idem_main
import Theorems.hex_3b.hex_06.Thm_GlobalTheory_JR_HypJ_main
import Theorems.hex_fb.hex_e9.Thm_GlobalTheory_JR_LamBound_main
import Theorems.hex_07.hex_40.Thm_GlobalTheory_JR_NormInt_main
import Theorems.hex_ee.hex_59.Thm_GlobalTheory_JR_OrbitProper_main
import Theorems.hex_36.hex_8b.Thm_GlobalTheory_JR_ScaleHaarL_main
import Theorems.hex_07.hex_6a.Thm_GlobalTheory_JR_TildeTest_main
import Theorems.hex_97.hex_fc.Thm_GlobalTheory_JR_UnramInt_main
import Theorems.hex_1c.hex_58.Thm_GlobalTheory_JR_WeilQuad_GaussTrans_main
import Theorems.hex_ec.hex_26.Thm_GlobalTheory_JR_WeilQuad_LargeLattice_main
import Theorems.hex_71.hex_3f.Thm_GlobalTheory_KapOrb_PullInj_main
import Theorems.hex_1b.hex_a3.Thm_GlobalTheory_LatVol_main
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_7b.hex_fe.Thm_GlobalTheory_LengthDualFunctional_main
import Theorems.hex_1f.hex_56.Thm_GlobalTheory_LengthQuotientSpanValuation_main
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_49.hex_c9.Thm_GlobalTheory_LowerTriangularMul_main
import Theorems.hex_18.hex_aa.Thm_GlobalTheory_MatrixEntryBound_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_dc.hex_b0.Thm_GlobalTheory_OrbitGrowth_main
import Theorems.hex_4f.hex_d7.Thm_GlobalTheory_PolynomialCoeffEq_main
import Theorems.hex_a4.hex_c2.Thm_GlobalTheory_PositiveFormRecursion_main
import Theorems.hex_6e.hex_fc.Thm_GlobalTheory_PowerTwoNormLowerBound_main
import Theorems.hex_c3.hex_b5.Thm_GlobalTheory_ProductLeftMaps_main
import Theorems.hex_94.hex_82.Thm_GlobalTheory_PullIntegral_main
import Theorems.hex_8a.hex_d7.Thm_GlobalTheory_RootsOfUnityInjectiveInertiaEigenvalues_main
import Theorems.hex_fe.hex_2d.Thm_GlobalTheory_ScalarSigmaBasis_main
import Theorems.hex_c0.hex_6d.Thm_GlobalTheory_SliceModelT_main
import Theorems.hex_24.hex_34.Thm_GlobalTheory_SmoothForms_SecondKind_main
import Theorems.hex_6d.hex_df.Thm_GlobalTheory_SpanQuotientTensor_main
import Theorems.hex_40.hex_d0.Thm_GlobalTheory_TargetStatementAlt_main
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_17.hex_5c.Thm_GlobalTheory_TwistBC_main
import Theorems.hex_e7.hex_cf.Thm_GlobalTheory_UnimodularLatticeLemma_main
import Theorems.hex_4d.hex_a3.Thm_GlobalTheory_UnitPairNorm_main
import Theorems.hex_aa.hex_f4.Thm_GlobalTheory_UnitValueExistence_main
import Theorems.hex_df.hex_ed.Thm_GlobalTheory_UpperUnipotentMul_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_55.hex_a3.Thm_P2M_GlobalTheory_ExistsNatMulIsIntegral__main_38cfb947c5e1
import Theorems.hex_00.hex_f7.Thm_PI_LocGlobInclWork_main
import Theorems.hex_00.hex_86.Thm_PI_QmLemDWork_main
import Theorems.hex_01.hex_de.Thm_PI_QmSandwichWork_main
import Theorems.hex_19.hex_3e.Thm_PI_QnWCellW_main
import Theorems.hex_9e.hex_0e.Thm_PI_UnitaryCorollaryDerivatives_CRH_main
import Theorems.hex_8a.hex_6c.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_QRG_main
import Theorems.hex_8e.hex_64.Thm_PI_WeylForKWork_DimensionInduction_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open GlobalTheory.CompanionTheory.DcosProduct (dc mem_dc_mul inv_mul_mem_of_dc tdiag_add conj_entry)
open PositivityTheory.Rg.BcN.F2 (hconv hk IsHk)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwHeckeMul
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CompanionTheory.IwHeckeMul.main : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (w : Pl E) (a : ℕ) (ϖ : (w.adicCompletion E)ˣ), ordL (ϖ : w.adicCompletion E) = 1 → ∀ (x x' : Fin a → ℤ), Antitone x → Antitone x' → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GLw a w) V) (v : V), (∀ k ∈ iwGL a w, π k v = v) → ∑ᶠ q : GLw a w ⧸ iwGL a w, dcos a w (tdiag ϖ (x + x')) q.out • π q.out v = ∑ᶠ q : GLw a w ⧸ iwGL a w, dcos a w (tdiag ϖ x) q.out • π q.out (∑ᶠ q' : GLw a w ⧸ iwGL a w, dcos a w (tdiag ϖ x') q'.out • π q'.out v) := by sorry
