-- Prove2me | Theorems.hex_5b.hex_d3.Thm_GlobalTheory_TranslateSpan_natDegree_diff_le
-- name    : GlobalTheory.TranslateSpan.natDegree_diff_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:58:46.468011+00:00
-- url     : https://prove2.me/theorems/5bd30640-4504-483e-81c1-9508ead2b786
-- title:
--   Translate Span: nat Degree diff le
-- statement:
--   The Translate Span construction uses the nat Degree diff le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialPolynomialCharSpan.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialPolynomialCharSpan.lean#L13-L16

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

theorem GlobalTheory.TranslateSpan.natDegree_diff_le (a b r : ℂ) (p : ℂ[X]) : (diff a b r p).natDegree ≤ p.natDegree := by sorry
