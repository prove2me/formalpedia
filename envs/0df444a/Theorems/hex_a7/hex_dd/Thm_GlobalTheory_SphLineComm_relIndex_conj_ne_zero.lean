-- Prove2me | Theorems.hex_a7.hex_dd.Thm_GlobalTheory_SphLineComm_relIndex_conj_ne_zero
-- name    : GlobalTheory.SphLineComm.relIndex_conj_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:01:03.923733+00:00
-- url     : https://prove2.me/theorems/a7dd15f5-4dd3-512f-a6d0-1f4347ea8e88
-- title:
--   Sph Line Comm: rel Index conj ne zero
-- statement:
--   The Sph Line Comm construction uses the rel Index conj ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexConjNeZero.lean#L57-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexConjNeZero.lean#L57-L131

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_21.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKLeLocU
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexConjNeZero
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory GlobalTheory.SphLineComm

theorem GlobalTheory.SphLineComm.relIndex_conj_ne_zero {G V : Type} [Group G] [AddCommGroup V] (ρ : G →* AddMonoid.End V)
    (L : AddSubgroup V) (K : Subgroup G) (hK : ∀ k, k ∈ K ↔ ∀ z ∈ L, ρ k z ∈ L ∧ ρ k⁻¹ z ∈ L)
    (π : V →+ V) (hπ : ∀ k z, ρ k z - z = ρ k (π z) - π z) (hπ' : ∀ k z, ρ k (π z) = π (ρ k z))
    (g : G) (n : ℕ) (htf : ∀ x : V, n • x = 0 → x = 0) (hg : ∀ z ∈ L, n • ρ g z ∈ L ∧ n • ρ g⁻¹ z ∈ L)
    (S : Finset V) (hS : ∀ s ∈ S, s ∈ L) (hfin : ∀ z ∈ L, ∃ s ∈ S, ∃ y ∈ L, π z - s = (n * n) • y) :
    (K.map (MulAut.conj g).toMonoidHom).relIndex K ≠ 0 := by sorry
