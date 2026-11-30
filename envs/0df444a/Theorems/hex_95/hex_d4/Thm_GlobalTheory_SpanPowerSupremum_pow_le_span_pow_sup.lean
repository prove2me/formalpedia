-- Prove2me | Theorems.hex_95.hex_d4.Thm_GlobalTheory_SpanPowerSupremum_pow_le_span_pow_sup
-- name    : GlobalTheory.SpanPowerSupremum.pow_le_span_pow_sup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:40:51.618364+00:00
-- url     : https://prove2.me/theorems/95d4f58f-cffb-4f1d-a1ce-18286c27d410
-- title:
--   Span Power Supremum: pow le span pow sup
-- statement:
--   The Span Power Supremum construction uses the pow le span pow sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowLeSpanPowSup.lean#L26-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowLeSpanPowSup.lean#L26-L52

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

theorem GlobalTheory.SpanPowerSupremum.pow_le_span_pow_sup {A : Type} [CommRing A] [IsDedekindDomain A] {Q : Ideal A}
    [Q.IsPrime] (hQ : Q ≠ ⊥) {π : A} (h1 : π ∈ Q) (h2 : π ∉ Q ^ (2 : ℕ)) (m : ℕ) :
    Q ^ m ≤ Ideal.span {π ^ m} ⊔ Q ^ (m + (1 : ℕ)) := by sorry
