-- Prove2me | Theorems.hex_72.hex_79.Thm_GlobalTheory_CurveCompletion_pow_le_span_sup
-- name    : GlobalTheory.CurveCompletion.pow_le_span_sup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:43:52.536465+00:00
-- url     : https://prove2.me/theorems/7279a3aa-7ca7-5bb4-af0b-0707a00654fc
-- title:
--   Curve Completion: pow le span sup
-- statement:
--   The Curve Completion construction uses the pow le span sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowerSeriesCompletionEmbedding.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowerSeriesCompletionEmbedding.lean#L23-L31

import Mathlib
import Definitions.hex_36.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImportsBis
import Definitions.hex_6b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Target
import Definitions.hex_01.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowLeSpanPowSup
import Definitions.hex_06.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowerSeriesCompletionEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.CurveCompletion
variable {A : Type} [CommRing A] [IsDedekindDomain A]

theorem GlobalTheory.CurveCompletion.pow_le_span_sup {Q : Ideal A} [Q.IsPrime] (hQ : Q ≠ ⊥) {π : A} (hπ : π ∈ Q)
    (hπ2 : π ∉ Q ^ 2) : ∀ m : ℕ, Q ^ m ≤ Ideal.span {π ^ m} ⊔ Q ^ (m + 1) := by sorry
