-- Prove2me | Theorems.hex_9a.hex_19.Thm_GlobalTheory_TranslateSpan_weight_diff_le
-- name    : GlobalTheory.TranslateSpan.weight_diff_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:48:03.749691+00:00
-- url     : https://prove2.me/theorems/9a19a6ed-a7c7-473b-93d8-420485ae8eae
-- title:
--   Translate Span: weight diff le
-- statement:
--   The Translate Span construction uses the weight diff le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialPolynomialCharSpan.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialPolynomialCharSpan.lean#L24-L29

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

theorem GlobalTheory.TranslateSpan.weight_diff_le (a b r : ℂ) (p : ℂ[X]) : weight (diff a b r p) ≤ weight p := by sorry
