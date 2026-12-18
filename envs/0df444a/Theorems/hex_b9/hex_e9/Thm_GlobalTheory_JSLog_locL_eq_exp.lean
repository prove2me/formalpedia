-- Prove2me | Theorems.hex_b9.hex_e9.Thm_GlobalTheory_JSLog_locL_eq_exp
-- name    : GlobalTheory.JSLog.locL_eq_exp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:37:54.332099+00:00
-- url     : https://prove2.me/theorems/b9e910f7-96f6-5cd4-b106-5915810ec012
-- title:
--   JSLog: loc L eq exp
-- statement:
--   The JSLog construction uses the loc L eq exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalRankinSelbergLogarithmFormula.lean#L57-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalRankinSelbergLogarithmFormula.lean#L57-L81

import Mathlib
import Definitions.hex_41.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxLocLConjBound
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_5b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergPartialLPoleAtOneConjStatement
import Definitions.hex_46.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalRankinSelbergLogarithmFormula
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_2b.hex_f4.Thm_GlobalTheory_HCKTypes_Rel_sum
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_d5.Thm_GlobalTheory_LeviConstTerm_IsBlockSL2Embedding_map
import Theorems.hex_bd.hex_a3.Thm_GlobalTheory_MultMem_LinOn_sum
import Theorems.hex_a9.hex_9d.Thm_GlobalTheory_OneRep_Repr_sum
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_0c.hex_63.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sum
import Theorems.hex_c1.hex_3f.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sum
import Theorems.hex_1f.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_OpBound_sum
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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

theorem GlobalTheory.JSLog.locL_eq_exp (q : ℕ) (A B : Multiset ℂˣ) (s : ℂ)
    (h : ∀ α ∈ A, ∀ β ∈ B, ‖(α : ℂ)‖ * ‖(β : ℂ)‖ * (q : ℝ) ^ (-s.re) < 1) :
    Summable (fun r : ℕ => ‖(A.map fun a : ℂˣ => (a : ℂ) ^ (r + 1)).sum *
        (B.map fun b : ℂˣ => (b : ℂ) ^ (r + 1)).sum * (q : ℂ) ^ (-(((r + 1 : ℕ) : ℂ) * s)) / ((r + 1 : ℕ) : ℂ)‖) ∧
      locL q A B s = exp (∑' r : ℕ, (A.map fun a : ℂˣ => (a : ℂ) ^ (r + 1)).sum *
        (B.map fun b : ℂˣ => (b : ℂ) ^ (r + 1)).sum * (q : ℂ) ^ (-(((r + 1 : ℕ) : ℂ) * s)) / ((r + 1 : ℕ) : ℂ)) := by sorry
