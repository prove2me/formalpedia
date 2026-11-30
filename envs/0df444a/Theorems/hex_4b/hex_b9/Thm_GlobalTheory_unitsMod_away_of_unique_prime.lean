-- Prove2me | Theorems.hex_4b.hex_b9.Thm_GlobalTheory_unitsMod_away_of_unique_prime
-- name    : GlobalTheory.unitsMod_away_of_unique_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:43:10.917172+00:00
-- url     : https://prove2.me/theorems/4bb96a14-4c33-48fe-b31b-a3804bb1cdb0
-- title:
--   Global Theory: units Mod away of unique prime
-- statement:
--   The Global Theory construction uses the units Mod away of unique prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramFiberMeasuresUniqueAe.lean#L5-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramFiberMeasuresUniqueAe.lean#L5-L37

import Mathlib
import Definitions.hex_74.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramFiberMeasuresUniqueAe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.unitsMod_away_of_unique_prime (B D : Type) [CommRing B] [CommRing D] [Algebra B D]
    (f : B) (P : Ideal B) (Q : Ideal D) (g : D)
    (hQP : Q.comap (algebraMap B D) = P)
    (huniq : ∀ Q' : Ideal D, Q'.IsPrime → algebraMap B D f ∈ Q' → g ∉ Q' → Q' = Q) :
    ∀ s : B, s ∉ P → ∃ t : Localization.Away g,
      algebraMap B (Localization.Away g) s * t - 1 ∈
        Ideal.span {algebraMap B (Localization.Away g) f} := by sorry
