-- Prove2me | Theorems.hex_7e.hex_85.Thm_GlobalTheory_TranslateSpan_mem_spanTr
-- name    : GlobalTheory.TranslateSpan.mem_spanTr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:48:22.632796+00:00
-- url     : https://prove2.me/theorems/7e854871-d1fc-4170-9ba9-3d81f9ae8a82
-- title:
--   Translate Span: mem span Tr
-- statement:
--   The Translate Span construction uses the mem span Tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialPolynomialCharSpan.lean#L100-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialPolynomialCharSpan.lean#L100-L134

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

theorem GlobalTheory.TranslateSpan.mem_spanTr (hL : ∀ x y, L (x * y) = L x + L y) (h0 : ∃ t, L t ≠ 0)
    (hχ : Function.Injective χ) (i₀ : ι) (n : ℕ) :
    ∀ P : ι → ℂ[X], ∑ i, weight (P i) = n → P i₀ ≠ 0 →
      (fun t => ((χ i₀ t : ℂˣ) : ℂ)) ∈ spanTr L χ P := by sorry
