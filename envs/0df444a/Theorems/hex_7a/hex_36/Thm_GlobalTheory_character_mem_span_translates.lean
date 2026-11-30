-- Prove2me | Theorems.hex_7a.hex_36.Thm_GlobalTheory_character_mem_span_translates
-- name    : GlobalTheory.character_mem_span_translates
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:19:20.576674+00:00
-- url     : https://prove2.me/theorems/7a36c247-65d4-5b10-b216-12bb9f762a2e
-- title:
--   Global Theory: character mem span translates
-- statement:
--   The Global Theory construction uses the character mem span translates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialPolynomialCharSpan.lean#L141-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialPolynomialCharSpan.lean#L141-L148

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
open GlobalTheory

theorem GlobalTheory.character_mem_span_translates :
    ∀ (G : Type) [CommGroup G] (L : G → ℝ), (∀ x y, L (x * y) = L x + L y) → (∃ t, L t ≠ 0) →
    ∀ (ι : Type) [Fintype ι] (χ : ι → G →* ℂˣ), Function.Injective χ →
    ∀ (P : ι → ℂ[X]) (i₀ : ι), P i₀ ≠ 0 →
      (fun t => ((χ i₀ t : ℂˣ) : ℂ)) ∈ Submodule.span ℂ (Set.range fun s : G => fun t : G =>
        ∑ i, (P i).eval ((L (s * t) : ℝ) : ℂ) * ((χ i (s * t) : ℂˣ) : ℂ)) := by sorry
