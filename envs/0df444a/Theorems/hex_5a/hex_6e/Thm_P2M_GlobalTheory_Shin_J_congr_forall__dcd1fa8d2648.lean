-- Prove2me | Theorems.hex_5a.hex_6e.Thm_P2M_GlobalTheory_Shin_J_congr_forall__dcd1fa8d2648
-- name    : P2M_GlobalTheory_Shin_J_congr_forall__dcd1fa8d2648
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:31:55.321605+00:00
-- url     : https://prove2.me/theorems/5a6e23c7-fc04-4bcd-b065-fb79cfeab309
-- title:
--   P2 M Global Theory Shin J congr forall  dcd1fa8d2648: P2 M Global Theory Shin J congr forall  dcd1fa8d2648
-- statement:
--   The P2 M Global Theory Shin J congr forall  dcd1fa8d2648 construction uses the P2 M Global Theory Shin J congr forall  dcd1fa8d2648 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraProductShintaniLiftGalois.lean#L20-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraProductShintaniLiftGalois.lean#L20-L33

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_e4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterGLFiniteFieldFrobeniusPowStatement
import Definitions.hex_6f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraProductCuspidalGLFrobeniusPowStatement
import Definitions.hex_3c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraProductCuspidalGLListPropertiesStatement
import Definitions.hex_a3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraProductShintaniLiftGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin

theorem P2M_GlobalTheory_Shin_J_congr_forall__dcd1fa8d2648 {F : Type} [Field F] (θ : AlgebraicClosure F →* ℂ) {L₁ L₂ : List (ℕ × ℕ)}
    (h : List.Forall₂ (fun p p' : ℕ × ℕ => p.1 = p'.1 ∧ cusp θ p.1 p.2 = cusp θ p.1 p'.2) L₁ L₂) :
    J θ L₁ = J θ L₂ := by sorry

alias «GlobalTheory».«Shin».«J_congr_forall₂» := P2M_GlobalTheory_Shin_J_congr_forall__dcd1fa8d2648
