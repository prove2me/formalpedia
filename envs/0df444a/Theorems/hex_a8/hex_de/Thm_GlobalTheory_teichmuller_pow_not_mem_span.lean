-- Prove2me | Theorems.hex_a8.hex_de.Thm_GlobalTheory_teichmuller_pow_not_mem_span
-- name    : GlobalTheory.teichmuller_pow_not_mem_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:42:50.47083+00:00
-- url     : https://prove2.me/theorems/a8dea7a0-20fc-536a-bc7a-41d5fd7e3a9d
-- title:
--   Global Theory: teichmuller pow not mem span
-- statement:
--   The Global Theory construction uses the teichmuller pow not mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TeichmullerDistinguishedSpanIsPrimeAndNotMem.lean#L50-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TeichmullerDistinguishedSpanIsPrimeAndNotMem.lean#L50-L68

import Mathlib
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorTeichmullerIsAdicCompleteOfPerfectStatement
import Definitions.hex_7e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerDistinguishedRegularSequenceStatement
import Definitions.hex_56.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerDistinguishedSpanIsPrimeAndNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory
variable (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [CharP O l] [PerfectRing O l]
  (x : O) (e : ℕ) (w E' : WittVector l O)

theorem GlobalTheory.teichmuller_pow_not_mem_span (hx : x ≠ 0) (hxu : ¬ IsUnit x) (he : 0 < e) (hw : IsUnit w)
    (hE : E' = WittVector.teichmuller l x ^ e + ((l : ℕ) : WittVector l O) * w) (N : ℕ) :
    WittVector.teichmuller l x ^ N ∉ Ideal.span {E'} := by sorry
