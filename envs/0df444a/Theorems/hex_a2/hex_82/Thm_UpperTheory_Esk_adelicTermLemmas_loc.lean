-- Prove2me | Theorems.hex_a2.hex_82.Thm_UpperTheory_Esk_adelicTermLemmas_loc
-- name    : UpperTheory.Esk.adelicTermLemmas.loc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T17:08:41.815499+00:00
-- url     : https://prove2.me/theorems/a282adf0-a1b6-5b47-b2d5-8486cf58f286
-- title:
--   adelic Term Lemmas: loc
-- statement:
--   The adelic Term Lemmas construction uses the loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ValuationDetCongruenceSubgroupEqOne.lean#L135-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ValuationDetCongruenceSubgroupEqOne.lean#L135-L237

import Definitions.hex_06.hex_c6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IsHolVOf
import Definitions.hex_7e.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_CompactBoxLattices_GlFacts
import Definitions.hex_7a.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ScalarStabilizers_FinSupp
import Definitions.hex_bd.hex_bc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ValuationDetCongruenceSubgroupEqOne
import Theorems.hex_51.hex_fd.Thm_Formalism_FourierDecayAlt_P_Fr3_zc
import Theorems.hex_cc.hex_e1.Thm_Formalism_FourierDecayAlt_P_Fr9_zc
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_f7.hex_b8.Thm_Formalism_L2_Ker_Nbr_count
import Theorems.hex_b2.hex_5f.Thm_Formalism_L2_SG_Pf_Cnt_StabilizerQuotient_count
import Theorems.hex_23.hex_78.Thm_Formalism_L2_Th1_F_EvenThetaIsogeny_count
import Theorems.hex_c5.hex_b8.Thm_Formalism_LFunctionChainParameters_LatticeToWeightTransfer_Model_count
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_03.hex_43.Thm_Formalism_NormUnitaryCountingLemmas_WeightCompositions_count
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_02.hex_de.Thm_PI_WeylForKWork_DimensionInduction_count
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Sd UpperTheory.V.Sd.Wc
open scoped Matrix NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.adelicTermLemmas
variable {F : Type} [Field F] [NumberField F]
variable [IsTotallyReal F]
variable {l : ℕ} [Fact l.Prime] {ι : Qbar l ≃+* ℂ} (D : LDat F ι)
open Classical

theorem UpperTheory.Esk.adelicTermLemmas.loc (hU : GUnit) {c : Pl F → ℕ} (hc : ∀ v, c (D.pl v) = 1) {W : List (Pl F)} {r : ℕ} (hr : 1 ≤ r)
    (hW : ∀ v, r ≤ W.count (D.pl v)) {n : ℕ} {a : Fin n → GF F} (hR : IsReps c W a) {γ : GL (Fin 2) F} {x : GF F} {i : Fin n}
    {k : GF F} (hk : k ∈ Kc c) {z : (Af F)ˣ} (hrel : jF F γ = x * (a i * k⁻¹ * zc F z⁻¹) * x⁻¹) (v : InfinitePlace F) (N : ℕ) :
    ∃ τ δ U : ℂ, v.embedding γ.val.trace = (D.ea v z)⁻¹ * τ ∧ v.embedding γ.val.det = ((D.ea v z)⁻¹) ^ 2 * δ ∧
      nu ι τ ≤ 1 ∧ nu ι δ ≤ 1 ∧ nu ι δ ≤ nu ι l ^ r ∧ nu ι U ≤ 1 ∧ δ * U = (l : ℂ) ^ W.count (D.pl v) ∧
      ∀ t : ℕ, (l - 1) * l ^ N ∣ t → nu ι (τ ^ (2 * t) - 1) ≤ nu ι l ^ N ∧ nu ι (U ^ t - 1) ≤ nu ι l ^ N := by sorry
