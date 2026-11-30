-- Prove2me | Theorems.hex_d1.hex_72.Thm_GlobalTheory_TranslateSpan_spanTr_diff_le
-- name    : GlobalTheory.TranslateSpan.spanTr_diff_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:48:01.571614+00:00
-- url     : https://prove2.me/theorems/d1727744-4bd7-5f9d-afa1-cfed4e214068
-- title:
--   Translate Span: span Tr diff le
-- statement:
--   The Translate Span construction uses the span Tr diff le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialPolynomialCharSpan.lean#L82-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialPolynomialCharSpan.lean#L82-L98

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
variable {G : Type} [CommGroup G] (L : G → ℝ) {ι : Type} [Fintype ι] (χ : ι → G →* ℂˣ)

theorem GlobalTheory.TranslateSpan.spanTr_diff_le (hL : ∀ x y, L (x * y) = L x + L y) (P : ι → ℂ[X]) (s : G) (a : ℂ) :
    spanTr L χ (fun i => diff (χ i s : ℂˣ) a (L s) (P i)) ≤ spanTr L χ P := by sorry
