-- Prove2me | Theorems.hex_bd.hex_71.Thm_GlobalTheory_CartanRestrict_isCartan_restrict
-- name    : GlobalTheory.CartanRestrict.isCartan_restrict
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:33:51.164825+00:00
-- url     : https://prove2.me/theorems/bd71556f-971d-5cc8-9484-d1c2440be3a2
-- title:
--   Cartan Restrict: is Cartan restrict
-- statement:
--   The Cartan Restrict construction uses the is Cartan restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneCartanInvolution.lean#L9-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneCartanInvolution.lean#L9-L35

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_12.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneCartanInvolution
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.CartanRestrict

theorem GlobalTheory.CartanRestrict.isCartan_restrict {n m : ℕ} {M θ : Matrix (Fin n) (Fin n) ℂ} {θ₁ : Matrix (Fin m) (Fin m) ℂ}
    {ι : Matrix (Fin n) (Fin m) ℂ} {L : Matrix (Fin m) (Fin n) ℂ} (hL : L * ι = 1) (h : IsCartan M θ)
    (hι : θ * ι = ι * θ₁) : IsCartan (ιᵀ * M * ι.map star) θ₁ := by sorry
