-- Prove2me | Theorems.hex_72.hex_42.Thm_GlobalTheory_T_teichmullerDistinguished_span_isPrime_and_not_mem
-- name    : GlobalTheory.T.teichmullerDistinguished_span_isPrime_and_not_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:41:35.78889+00:00
-- url     : https://prove2.me/theorems/72424e0e-5ecc-550a-9f7d-6f77dd112ef0
-- title:
--   T: teichmuller Distinguished span is Prime and not mem
-- statement:
--   The T construction uses the teichmuller Distinguished span is Prime and not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TeichmullerDistinguishedSpanIsPrimeAndNotMemStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TeichmullerDistinguishedSpanIsPrimeAndNotMemStatement.lean#L5-L6

import Mathlib
import Definitions.hex_56.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerDistinguishedSpanIsPrimeAndNotMem
import Definitions.hex_b0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerDistinguishedSpanIsPrimeAndNotMemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.teichmullerDistinguished_span_isPrime_and_not_mem : ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [ValuationRing O] [CharP O l] [PerfectRing O l] (x : O), x ≠ 0 → ¬ IsUnit x → IsAdicComplete (Ideal.span {x}) O → ∀ (e : ℕ) (w E' : WittVector l O), 0 < e → IsUnit w → E' = WittVector.teichmuller l x ^ e + ((l : ℕ) : WittVector l O) * w → (Ideal.span {E'}).IsPrime ∧ ((l : ℕ) : WittVector l O) ∉ Ideal.span {E'} := by sorry
