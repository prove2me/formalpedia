-- Prove2me | Theorems.hex_c8.hex_5f.Thm_GlobalTheory_GensModNsmul_exists_gens_mod_nsmul_of_injective
-- name    : GlobalTheory.GensModNsmul.exists_gens_mod_nsmul_of_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:40:56.900196+00:00
-- url     : https://prove2.me/theorems/c85fe53d-f0e4-4a0f-8729-585f58b15912
-- title:
--   Gens Mod Nsmul: exists gens mod nsmul of injective
-- statement:
--   The Gens Mod Nsmul construction uses the exists gens mod nsmul of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGensModNsmulOfFgNumberField.lean#L43-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGensModNsmulOfFgNumberField.lean#L43-L79

import Mathlib
import Definitions.hex_b6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGensModNsmulOfFgNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.GensModNsmul

theorem GlobalTheory.GensModNsmul.exists_gens_mod_nsmul_of_injective (E : Type) [Field E] [NumberField E] (M : ℕ) (hM : 1 ≤ M)
    (r : ℕ) : ∀ (N : Type) [AddCommGroup N] [Module (𝓞 E) N] [Module.Finite (𝓞 E) N]
    (f : N →ₗ[𝓞 E] (Fin r → E)), Function.Injective f →
    ∃ e : Fin r → N, ∀ x : N, ∃ o : Fin r → 𝓞 E, ∃ y : N, x = ∑ i, o i • e i + M • y := by sorry
