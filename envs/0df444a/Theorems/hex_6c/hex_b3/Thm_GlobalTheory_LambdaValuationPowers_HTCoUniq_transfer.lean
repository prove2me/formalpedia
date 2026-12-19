-- Prove2me | Theorems.hex_6c.hex_b3.Thm_GlobalTheory_LambdaValuationPowers_HTCoUniq_transfer
-- name    : GlobalTheory.LambdaValuationPowers.HTCoUniq.transfer
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T17:22:47.373549+00:00
-- url     : https://prove2.me/theorems/6cb3a4b7-983f-5a0e-96d9-d8f762757147
-- title:
--   HTCo Uniq: transfer
-- statement:
--   The HTCo Uniq construction uses the transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UniqTrue.lean#L72-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UniqTrue.lean#L72-L99

import Mathlib
import Definitions.hex_c5.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsEqSubOfMemCob
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Definitions.hex_c2.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedCongrAxLemmaOddPrimeStatement
import Definitions.hex_5e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateDiscreteInertiaKummerCoboundaryBoundStatement
import Definitions.hex_a7.hex_cb.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_ExistsApplyEqOfMemDec
import Definitions.hex_95.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UniqTrue
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_ff.hex_dc.Thm_Formalism_HN_Rerealization_transfer
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_32.hex_38.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_GTAlt_transfer
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_96.hex_9c.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_transfer
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_87.hex_2d.Thm_Formalism_SLP_P_transfer
import Theorems.hex_c7.hex_d2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_TransferAt_transfer
import Theorems.hex_65.hex_0b.Thm_GlobalTheory_KeyBasis_transfer
import Theorems.hex_8c.hex_7b.Thm_GlobalTheory_LevelDict_transfer
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_43.hex_bd.Thm_GlobalTheory_Reg_ChartInt_transfer
import Theorems.hex_10.hex_bb.Thm_GlobalTheory_SS_SpecialCount_transfer
import Theorems.hex_2c.hex_8e.Thm_GlobalTheory_SecLimit_IsBas_transfer
import Theorems.hex_d0.hex_b5.Thm_GlobalTheory_SecRingIso_PresMul_transfer
import Theorems.hex_36.hex_db.Thm_GlobalTheory_SharpAdjoint_transfer
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
noncomputable section
open GlobalTheory GlobalTheory.LambdaValuationPowers GlobalTheory.LambdaValuationPowers.HTCoUniq
variable {K : Type} [NormedField K] [IsUltrametricDist K]
variable {Γ : Type} [Group Γ] [MulSemiringAction Γ K]

theorem GlobalTheory.LambdaValuationPowers.HTCoUniq.transfer (hn : ∀ (g : Γ) (x : K), ‖g • x‖ = ‖x‖) (H : Subgroup Γ) [Fintype (Γ ⧸ H)] {lam : Γ → K} {π d y : K}
    (hd : ‖d‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hl : ∀ s, ‖lam s‖ ≤ 1) (hfix : ∀ g s : Γ, g • lam s = lam s)
    (hadd : ∀ s t, lam (s * t) - lam s - lam t ∈ ball π)
    (h1 : ∀ h ∈ H, d * lam h - (h • y - y) ∈ ball π) (h2 : ∀ h ∈ H, h • d - d ∈ ball π) :
    ∃ X : K, ‖X‖ ≤ 1 ∧ ∀ s : Γ, (∑ q : Γ ⧸ H, q.out • d) * lam s - (s • X - X) ∈ ball π := by sorry
