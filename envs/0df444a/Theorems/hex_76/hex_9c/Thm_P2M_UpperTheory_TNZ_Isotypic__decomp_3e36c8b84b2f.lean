-- Prove2me | Theorems.hex_76.hex_9c.Thm_P2M_UpperTheory_TNZ_Isotypic__decomp_3e36c8b84b2f
-- name    : P2M_UpperTheory_TNZ_Isotypic__decomp_3e36c8b84b2f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T11:35:09.727739+00:00
-- url     : https://prove2.me/theorems/769ccef0-0e96-5687-a85e-d7bec8b38fb0
-- title:
--   P2 M Upper Theory TNZ Isotypic  decomp 3e36c8b84b2f: P2 M Upper Theory TNZ Isotypic  decomp 3e36c8b84b2f
-- statement:
--   The P2 M Upper Theory TNZ Isotypic  decomp 3e36c8b84b2f construction uses the P2 M Upper Theory TNZ Isotypic  decomp 3e36c8b84b2f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L103-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L103-L154

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_80.hex_10.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Isotypic__571165af50da387d
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_c6.hex_44.Thm_Formalism_FG_InvIntVAux_decomp
import Theorems.hex_bc.hex_c6.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_decomp
import Theorems.hex_0e.hex_6d.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_decomp
import Theorems.hex_4a.hex_40.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_decomp
import Theorems.hex_b2.hex_4a.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_decomp
import Theorems.hex_ab.hex_56.Thm_Formalism_FourierDecayAlt_P_NFRadRedA_decomp
import Theorems.hex_15.hex_71.Thm_Formalism_FourierDecayAlt_P_NFx2_decomp
import Theorems.hex_1e.hex_ce.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_decomp
import Theorems.hex_71.hex_2b.Thm_Formalism_FourierDecayAlt_P_S3x8_decomp
import Theorems.hex_d4.hex_88.Thm_Formalism_GM_QuotientRingDecomposition_decomp
import Theorems.hex_85.hex_00.Thm_Formalism_GM_leadingTermLemmas_decomp
import Theorems.hex_0e.hex_c5.Thm_Formalism_HC_Der_decomp
import Theorems.hex_b2.hex_c3.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsASD_decomp
import Theorems.hex_34.hex_4c.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_LowHighPartSplit_decomp
import Theorems.hex_5a.hex_18.Thm_Formalism_InvariantFactorPaths_KP_LL_decomp
import Theorems.hex_e9.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_proj
import Theorems.hex_66.hex_39.Thm_Formalism_L2_SG_Pf_FormAllPf_decomp
import Theorems.hex_36.hex_b5.Thm_Formalism_L2_SG_Pf_LatDictZ_Z3_decomp
import Theorems.hex_7c.hex_78.Thm_Formalism_L2_SG_Pf_LatEx_decomp
import Theorems.hex_cb.hex_ee.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_decomp
import Theorems.hex_37.hex_b5.Thm_Formalism_L2_SG_PoincareInHH_Cut_decomp
import Theorems.hex_5b.hex_12.Thm_Formalism_LT_InvIntP_decomp
import Theorems.hex_20.hex_fc.Thm_Formalism_MainNotions_G_Inhab_decomp
import Theorems.hex_59.hex_95.Thm_Formalism_MainNotions_LocalModelPeriodLattices_decomp
import Theorems.hex_39.hex_39.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FrTanAlg_decomp
import Theorems.hex_4d.hex_5f.Thm_GlobalTheory_EtaProduct_decomp
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_98.hex_6b.Thm_GlobalTheory_IdemModTwo_SplitAt_decomp
import Theorems.hex_1c.hex_12.Thm_GlobalTheory_KS_EpsBundle_decomp
import Theorems.hex_f2.hex_fe.Thm_GlobalTheory_LGrp_LeviDatum_decomp
import Theorems.hex_fe.hex_03.Thm_GlobalTheory_MemLoc_TateTwist_decomp
import Theorems.hex_ec.hex_71.Thm_GlobalTheory_Proof_latticeSandwich_of_latticeNormalForm_decomp
import Theorems.hex_b3.hex_e9.Thm_GlobalTheory_Proof_lattice_normal_form_coordinates_decomp
import Theorems.hex_13.hex_ad.Thm_GlobalTheory_UnitarySwap_SelfDual_decomp
import Theorems.hex_e6.hex_93.Thm_PIW_AdelicOrbitU_decomp
import Theorems.hex_1f.hex_cd.Thm_PI_KoszulExact_decomp
import Theorems.hex_56.hex_fb.Thm_PI_LevelKSplit_W_NCL_decomp
import Theorems.hex_3e.hex_af.Thm_PI_ScPiBuildW_Loc_LocFrame_decomp
import Theorems.hex_52.hex_12.Thm_PI_StabSplit_Alg_decomp
import Theorems.hex_80.hex_be.Thm_PI_TwistedEisensteinNonvanishing_W_NTA_decomp
import Theorems.hex_46.hex_18.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_decomp
import Theorems.hex_a0.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_H1_RB_decomp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Module
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Isotypic₂
variable {Γ : Type*} [Group Γ] {V : Type*} [AddCommGroup V] [Module ℂ V]
variable [Fintype Γ]

theorem P2M_UpperTheory_TNZ_Isotypic__decomp_3e36c8b84b2f [FiniteDimensional ℂ V] {ι : Type*} [Fintype ι] (R : Γ →* Module.End ℂ V)
    (χ : ι → Γ →* ℂˣ) (d : ι → ℕ) (hχ : Function.Injective χ)
    (htr : ∀ g, LinearMap.trace ℂ V (R g) = ∑ b, (d b : ℂ) * (χ b g : ℂ))
    (hdim : ∑ b, d b = finrank ℂ V) :
    (∀ b, finrank ℂ (eigSub R (χ b)) = d b) ∧ ∀ v, v = ∑ b, proj R (χ b) v := by sorry

alias «UpperTheory».«TNZ».«Isotypic₂».«decomp» := P2M_UpperTheory_TNZ_Isotypic__decomp_3e36c8b84b2f
