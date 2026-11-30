-- Prove2me | Theorems.hex_a6.hex_06.Thm_GlobalTheory_exists_global_uniformiser_above_prime
-- name    : GlobalTheory.exists_global_uniformiser_above_prime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:25:24.711151+00:00
-- url     : https://prove2.me/theorems/a606dca5-dc68-4f84-8809-e153b3fb38b3
-- title:
--   Global Theory: exists global uniformiser above prime
-- statement:
--   The Global Theory construction uses the exists global uniformiser above prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalUniformiserAbovePrime.lean#L7-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalUniformiserAbovePrime.lean#L7-L47

import Mathlib
import Definitions.hex_c9.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalUniformiserAbovePrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.exists_global_uniformiser_above_prime :
    ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F], ∃ ϖ z : 𝓞 F,
      ϖ * z - (p : 𝓞 F) ∈ Ideal.span {(p : 𝓞 F) ^ 2} ∧ (∃ n : ℕ, ϖ ^ n ∈ Ideal.span {(p : 𝓞 F)}) ∧
      IsReduced (𝓞 F ⧸ Ideal.span {(p : 𝓞 F), ϖ}) := by sorry
