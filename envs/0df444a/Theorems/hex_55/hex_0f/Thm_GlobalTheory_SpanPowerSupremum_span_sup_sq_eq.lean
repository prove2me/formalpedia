-- Prove2me | Theorems.hex_55.hex_0f.Thm_GlobalTheory_SpanPowerSupremum_span_sup_sq_eq
-- name    : GlobalTheory.SpanPowerSupremum.span_sup_sq_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:41:06.88775+00:00
-- url     : https://prove2.me/theorems/550fc22f-f9de-4b96-8d1b-13706c74b661
-- title:
--   Span Power Supremum: span sup sq eq
-- statement:
--   The Span Power Supremum construction uses the span sup sq eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowLeSpanPowSup.lean#L5-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowLeSpanPowSup.lean#L5-L24

import Mathlib
import Definitions.hex_01.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowLeSpanPowSup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SpanPowerSupremum

theorem GlobalTheory.SpanPowerSupremum.span_sup_sq_eq {A : Type} [CommRing A] [IsDedekindDomain A] {Q : Ideal A} [Q.IsPrime]
    (hQ : Q ≠ ⊥) {π : A} (h1 : π ∈ Q) (h2 : π ∉ Q ^ 2) :
    Ideal.span {π} ⊔ Q ^ 2 = Q := by sorry
