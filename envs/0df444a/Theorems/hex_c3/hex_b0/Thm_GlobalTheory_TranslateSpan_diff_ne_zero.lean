-- Prove2me | Theorems.hex_c3.hex_b0.Thm_GlobalTheory_TranslateSpan_diff_ne_zero
-- name    : GlobalTheory.TranslateSpan.diff_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:48:04.101377+00:00
-- url     : https://prove2.me/theorems/c3b064e9-e993-4c8a-98ee-b83c02febdd3
-- title:
--   Translate Span: diff ne zero
-- statement:
--   The Translate Span construction uses the diff ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialPolynomialCharSpan.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialPolynomialCharSpan.lean#L45-L49

import Mathlib
import Definitions.hex_0a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialPolynomialCharSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.TranslateSpan

theorem GlobalTheory.TranslateSpan.diff_ne_zero (a b r : ℂ) (p : ℂ[X]) (hab : a ≠ b) (hp : p ≠ 0) : diff a b r p ≠ 0 := by sorry
