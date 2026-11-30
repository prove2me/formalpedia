-- Prove2me | Theorems.hex_83.hex_71.Thm_GlobalTheory_T_localization_inverse_mod_f
-- name    : GlobalTheory.T.localization_inverse_mod_f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:24:34.238616+00:00
-- url     : https://prove2.me/theorems/837137eb-9868-46cb-83e6-22b9b3cea432
-- title:
--   T: localization inverse mod f
-- statement:
--   The T construction uses the localization inverse mod f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationInverseModF.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationInverseModF.lean#L5-L6

import Mathlib
import Definitions.hex_74.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramFiberMeasuresUniqueAe
import Mathlib
import Definitions.hex_6e.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationInverseModF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.localization_inverse_mod_f : ∀ (B D : Type) [CommRing B] [CommRing D] [Algebra B D] (f : B) (P : Ideal B) (Q : Ideal D) (g : D), Q.comap (algebraMap B D) = P → (∀ Q' : Ideal D, Q'.IsPrime → algebraMap B D f ∈ Q' → g ∉ Q' → Q' = Q) → ∀ s : B, s ∉ P → ∃ t : Localization.Away g, algebraMap B (Localization.Away g) s * t - 1 ∈ Ideal.span {algebraMap B (Localization.Away g) f} := by sorry
