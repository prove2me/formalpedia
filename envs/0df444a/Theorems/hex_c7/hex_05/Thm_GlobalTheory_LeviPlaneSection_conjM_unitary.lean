-- Prove2me | Theorems.hex_c7.hex_05.Thm_GlobalTheory_LeviPlaneSection_conjM_unitary
-- name    : GlobalTheory.LeviPlaneSection.conjM_unitary
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T23:05:36.623756+00:00
-- url     : https://prove2.me/theorems/c70574f7-7ba3-5cce-bf5c-85fe646fe1f5
-- title:
--   Levi Plane Section: conj M unitary
-- statement:
--   The Levi Plane Section construction uses the conj M unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneComplementForm.lean#L43-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneComplementForm.lean#L43-L58

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementForm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
open GlobalTheory GlobalTheory.LeviPlaneSection
open Matrix
variable {S : Type*} [CommRing S] {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}

theorem GlobalTheory.LeviPlaneSection.conjM_unitary (c : S →+* S) {Q : Matrix m (Fin k ⊕ Fin 2) S} {R : Matrix (Fin k ⊕ Fin 2) m S} {J : Matrix m m S}
    {J₁ : Matrix (Fin k) (Fin k) S} {S₂ : Matrix (Fin 2) (Fin 2) S}
    (hK : Qᵀ * J * Q.map c = fromBlocks J₁ 0 0 S₂) (hQR : Q * R = 1) {a : Matrix (Fin k) (Fin k) S}
    (ha : aᵀ * J₁ * a.map c = J₁) : (conjM Q R a)ᵀ * J * (conjM Q R a).map c = J := by sorry
