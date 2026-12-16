-- Prove2me | Theorems.hex_b6.hex_3c.Thm_UpperTheory_Cb_exists_mem_uIdeal_idempotent_mod_prime_pow
-- name    : UpperTheory.Cb.exists_mem_uIdeal_idempotent_mod_prime_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:39:05.051964+00:00
-- url     : https://prove2.me/theorems/b63cf7fa-5c4c-5125-ab54-38828421b26a
-- title:
--   Cb: exists mem u Ideal idempotent mod prime pow
-- statement:
--   The Cb construction uses the exists mem u Ideal idempotent mod prime pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/ExistsMemUIdealIdempotentModPrimePow.lean#L40-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/ExistsMemUIdealIdempotentModPrimePow.lean#L40-L103

import Mathlib
import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
import Definitions.hex_4f.hex_87.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ExistsMemUIdealIdempotentModPrimePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UPel.HT GlobalTheory.UPel.HT.ES

theorem UpperTheory.Cb.exists_mem_uIdeal_idempotent_mod_prime_pow :
    ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (r : ℤ) (w : Ideal (𝓞 D.F)) (e : ℕ), w ≠ ⊤ → uIdeal D r ≤ w → ∃ a ∈ uIdeal D r, (p : 𝓞 D.F) ^ e ∣ a + D.bar a - 1 ∧ (p : 𝓞 D.F) ^ e ∣ a * D.bar a := by sorry
