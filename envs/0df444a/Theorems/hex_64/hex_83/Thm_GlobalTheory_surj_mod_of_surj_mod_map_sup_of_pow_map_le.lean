-- Prove2me | Theorems.hex_64.hex_83.Thm_GlobalTheory_surj_mod_of_surj_mod_map_sup_of_pow_map_le
-- name    : GlobalTheory.surj_mod_of_surj_mod_map_sup_of_pow_map_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:42:02.778572+00:00
-- url     : https://prove2.me/theorems/64838b25-0455-4b90-8862-b96ec4e6e17b
-- title:
--   Global Theory: surj mod of surj mod map sup of pow map le
-- statement:
--   The Global Theory construction uses the surj mod of surj mod map sup of pow map le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalHermitianDiagonalizationUnits.lean#L5-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalHermitianDiagonalizationUnits.lean#L5-L71

import Mathlib
import Definitions.hex_dd.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHermitianDiagonalizationUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.surj_mod_of_surj_mod_map_sup_of_pow_map_le :
    ∀ (B A : Type) [CommRing B] [CommRing A] [Algebra B A] (I : Ideal B) (K : Ideal A) (N : ℕ),
      (∀ a : A, ∃ b : B, a - algebraMap B A b ∈ I.map (algebraMap B A) ⊔ K) →
      (I ^ N).map (algebraMap B A) ≤ K → ∀ a : A, ∃ b : B, a - algebraMap B A b ∈ K := by sorry
