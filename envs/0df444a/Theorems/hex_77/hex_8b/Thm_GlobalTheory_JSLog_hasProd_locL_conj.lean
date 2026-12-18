-- Prove2me | Theorems.hex_77.hex_8b.Thm_GlobalTheory_JSLog_hasProd_locL_conj
-- name    : GlobalTheory.JSLog.hasProd_locL_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T01:32:17.343403+00:00
-- url     : https://prove2.me/theorems/778bdbea-ffc8-53f4-8bed-220a9645c4d0
-- title:
--   JSLog: has Prod loc L conj
-- statement:
--   The JSLog construction uses the has Prod loc L conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalRankinSelbergLogarithmFormula.lean#L229-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalRankinSelbergLogarithmFormula.lean#L229-L297

import Mathlib
import Definitions.hex_41.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxLocLConjBound
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_5b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergPartialLPoleAtOneConjStatement
import Definitions.hex_46.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalRankinSelbergLogarithmFormula
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_FrobInj_sat
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_2b.hex_f4.Thm_GlobalTheory_HCKTypes_Rel_sum
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_d5.Thm_GlobalTheory_LeviConstTerm_IsBlockSL2Embedding_map
import Theorems.hex_bd.hex_a3.Thm_GlobalTheory_MultMem_LinOn_sum
import Theorems.hex_a9.hex_9d.Thm_GlobalTheory_OneRep_Repr_sum
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_0c.hex_63.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sum
import Theorems.hex_c1.hex_3f.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sum
import Theorems.hex_1f.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_OpBound_sum
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Complex ComplexConjugate NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.JSW
open GlobalTheory GlobalTheory.JSLog
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.JSLog.hasProd_locL_conj {a b : ℕ} (σ : CG E a) (σ' : CG E b)
    (hσ : σ.IsUnitary) (hσ' : σ'.IsUnitary) (T : Finset (HeightOneSpectrum (𝓞 E)))
    (hT : UnrOutside T σ) (hT' : UnrOutside T σ') (x : ℝ) (hx : 1 < x) :
    Summable (fun p : {w : HeightOneSpectrum (𝓞 E) // w ∉ T} × ℕ =>
      ‖((sat σ p.1.1).map fun α : ℂˣ => (α : ℂ) ^ (p.2 + 1)).sum *
        conj ((sat σ' p.1.1).map fun β : ℂˣ => (β : ℂ) ^ (p.2 + 1)).sum *
        ((Ideal.absNorm p.1.1.asIdeal : ℕ) : ℂ) ^ (-(((p.2 + 1 : ℕ) : ℂ) * (x : ℂ))) / ((p.2 + 1 : ℕ) : ℂ)‖) ∧
    HasSum (fun w : {w : HeightOneSpectrum (𝓞 E) // w ∉ T} => ∑' r : ℕ,
      ((sat σ w.1).map fun α : ℂˣ => (α : ℂ) ^ (r + 1)).sum *
        conj ((sat σ' w.1).map fun β : ℂˣ => (β : ℂ) ^ (r + 1)).sum *
        ((Ideal.absNorm w.1.asIdeal : ℕ) : ℂ) ^ (-(((r + 1 : ℕ) : ℂ) * (x : ℂ))) / ((r + 1 : ℕ) : ℂ))
      (∑' w : {w : HeightOneSpectrum (𝓞 E) // w ∉ T}, ∑' r : ℕ,
      ((sat σ w.1).map fun α : ℂˣ => (α : ℂ) ^ (r + 1)).sum *
        conj ((sat σ' w.1).map fun β : ℂˣ => (β : ℂ) ^ (r + 1)).sum *
        ((Ideal.absNorm w.1.asIdeal : ℕ) : ℂ) ^ (-(((r + 1 : ℕ) : ℂ) * (x : ℂ))) / ((r + 1 : ℕ) : ℂ)) ∧
    HasProd (fun w : {w : HeightOneSpectrum (𝓞 E) // w ∉ T} => locL (Ideal.absNorm w.1.asIdeal) (sat σ w.1)
        ((sat σ' w.1).map (Units.map (starRingEnd ℂ).toMonoidHom)) (x : ℂ))
      (exp (∑' w : {w : HeightOneSpectrum (𝓞 E) // w ∉ T}, ∑' r : ℕ,
      ((sat σ w.1).map fun α : ℂˣ => (α : ℂ) ^ (r + 1)).sum *
        conj ((sat σ' w.1).map fun β : ℂˣ => (β : ℂ) ^ (r + 1)).sum *
        ((Ideal.absNorm w.1.asIdeal : ℕ) : ℂ) ^ (-(((r + 1 : ℕ) : ℂ) * (x : ℂ))) / ((r + 1 : ℕ) : ℂ))) := by sorry
