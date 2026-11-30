-- Prove2me | Theorems.hex_97.hex_d9.Thm_GlobalTheory_ClopenEqualizer_exists_isClopen_equalizer
-- name    : GlobalTheory.ClopenEqualizer.exists_isClopen_equalizer
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:28:24.997934+00:00
-- url     : https://prove2.me/theorems/97d97fbc-7ff5-45f0-859b-566724cee78e
-- title:
--   Clopen Equalizer: exists is Clopen equalizer
-- statement:
--   The Clopen Equalizer construction uses the exists is Clopen equalizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsIsClopenEqualizer.lean#L7-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsIsClopenEqualizer.lean#L7-L34

import Mathlib
import Definitions.hex_6f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsClopenEqualizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits
open GlobalTheory GlobalTheory.ClopenEqualizer

theorem GlobalTheory.ClopenEqualizer.exists_isClopen_equalizer {P C S : Scheme.{0}} (c : C ⟶ S) [IsFinite c] [Etale c] (a b : P ⟶ C)
    (h : a ≫ c = b ≫ c) :
    ∃ (U : Set P), IsClopen U ∧ ∀ (T : Scheme.{0}) (y : T ⟶ P), y ≫ a = y ≫ b ↔ Set.range y ⊆ U := by sorry
