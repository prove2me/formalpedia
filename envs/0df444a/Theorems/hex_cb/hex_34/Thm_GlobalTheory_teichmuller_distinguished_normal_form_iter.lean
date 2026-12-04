-- Prove2me | Theorems.hex_cb.hex_34.Thm_GlobalTheory_teichmuller_distinguished_normal_form_iter
-- name    : GlobalTheory.teichmuller_distinguished_normal_form_iter
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:42:38.218871+00:00
-- url     : https://prove2.me/theorems/cb34c730-d80b-5e33-a90d-0965e4c64fa2
-- title:
--   Global Theory: teichmuller distinguished normal form iter
-- statement:
--   The Global Theory construction uses the teichmuller distinguished normal form iter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TeichmullerDistinguishedSpanIsPrimeAndNotMem.lean#L122-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TeichmullerDistinguishedSpanIsPrimeAndNotMem.lean#L122-L146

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
variable (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [ValuationRing O] [CharP O l]
  [PerfectRing O l] (x : O) (e : ℕ) (w E' : WittVector l O)

theorem GlobalTheory.teichmuller_distinguished_normal_form_iter (hw : IsUnit w)
    (hE : E' = WittVector.teichmuller l x ^ e + ((l : ℕ) : WittVector l O) * w) (n : ℕ) :
    ∀ a : WittVector l O,
    (∃ a' : WittVector l O, a - WittVector.teichmuller l x ^ (e * n) * a' ∈ Ideal.span {E'}) ∨
    ∃ y : O, y ∣ x ^ (e * n) ∧ ∃ u : WittVector l O, IsUnit u ∧
      a - WittVector.teichmuller l y * u ∈ Ideal.span {E'} := by sorry
