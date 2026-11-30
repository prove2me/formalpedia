-- Prove2me | Theorems.hex_4e.hex_80.Thm_GlobalTheory_SpanCompare_form_comb
-- name    : GlobalTheory.SpanCompare.form_comb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:06:05.167679+00:00
-- url     : https://prove2.me/theorems/4e804db8-1caa-5258-9d64-b968a99ae5f6
-- title:
--   Span Compare: form comb
-- statement:
--   The Span Compare construction uses the form comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormDecompositionComparison.lean#L22-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormDecompositionComparison.lean#L22-L32

import Mathlib
import Definitions.hex_72.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeTwoMulOfForallScale
import Definitions.hex_24.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormDecompositionComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix ComplexConjugate
open scoped ComplexOrder
open GlobalTheory GlobalTheory.SpanCompare

theorem GlobalTheory.SpanCompare.form_comb {n ι Tau : Type*} [Fintype n] [Fintype Tau] {d : Tau → ℕ} (v : ι → n → ℂ)
    (G : Matrix n n ℂ) (A : ∀ τ, Matrix (Fin (d τ)) (Fin (d τ)) ℂ)
    (x : ∀ τ, ι → Fin (d τ) → ℂ)
    (h : ∀ i i', HermFrame.form G (v i) (v i') = ∑ τ, HermFrame.form (A τ) (x τ i) (x τ i'))
    (s : Finset ι) (c : ι → ℂ) :
    HermFrame.form G (∑ i ∈ s, c i • v i) (∑ j ∈ s, c j • v j) =
      ∑ τ, HermFrame.form (A τ) (∑ i ∈ s, c i • x τ i) (∑ j ∈ s, c j • x τ j) := by sorry
