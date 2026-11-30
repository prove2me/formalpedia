-- Prove2me | Theorems.hex_b4.hex_49.Thm_GlobalTheory_rsp_append_of_flat_of_isRegularLocalRing_closedFibre
-- name    : GlobalTheory.rsp_append_of_flat_of_isRegularLocalRing_closedFibre
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:35:10.37546+00:00
-- url     : https://prove2.me/theorems/b449e1cd-4fe6-4af2-b235-c290077e1660
-- title:
--   Global Theory: rsp append of flat of is Regular Local Ring closed Fibre
-- statement:
--   The Global Theory construction uses the rsp append of flat of is Regular Local Ring closed Fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatExtensionRegularSequence.lean#L8-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatExtensionRegularSequence.lean#L8-L91

import Mathlib
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatExtensionRegularSequence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm.R.FinalTheorems
open GlobalTheory
open IsLocalRing

theorem GlobalTheory.rsp_append_of_flat_of_isRegularLocalRing_closedFibre :
    ∀ (A B : Type) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A]
      [IsNoetherianRing B] (φ : A →+* B) [IsLocalHom φ], φ.Flat →
      IsRegularLocalRing (B ⧸ (IsLocalRing.maximalIdeal A).map φ) →
      ∀ (n : ℕ) (r : Fin n → A), Rsp A n r →
        ∃ (g : ℕ) (s : Fin g → B), Rsp B (n + g) (Fin.append (fun i => φ (r i)) s) := by sorry
