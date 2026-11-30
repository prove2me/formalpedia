-- Prove2me | Theorems.hex_d7.hex_d2.Thm_GlobalTheory_T_exists_global_uniformizer_above_prime
-- name    : GlobalTheory.T.exists_global_uniformizer_above_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:40:24.947962+00:00
-- url     : https://prove2.me/theorems/d7d2055d-6f7a-4603-bc3a-0c5f0fc37afd
-- title:
--   T: exists global uniformizer above prime
-- statement:
--   The T construction uses the exists global uniformizer above prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalUniformiserAbovePrimeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalUniformiserAbovePrimeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c9.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalUniformiserAbovePrime
import Mathlib
import Definitions.hex_1d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalUniformiserAbovePrimeStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_global_uniformizer_above_prime : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F], ∃ ϖ z : 𝓞 F, ϖ * z - (p : 𝓞 F) ∈ Ideal.span {(p : 𝓞 F) ^ 2} ∧ (∃ n : ℕ, ϖ ^ n ∈ Ideal.span {(p : 𝓞 F)}) ∧ IsReduced (𝓞 F ⧸ Ideal.span {(p : 𝓞 F), ϖ}) := by sorry
