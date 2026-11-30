-- Prove2me | Theorems.hex_c7.hex_3d.Thm_GlobalTheory_RealEmbeddingLemmaFirst_main
-- name    : GlobalTheory.RealEmbeddingLemmaFirst.main
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:33:58.619431+00:00
-- url     : https://prove2.me/theorems/c73d5116-81eb-44b2-96b4-736b67422b6f
-- title:
--   Real Embedding Lemma First: main
-- statement:
--   The Real Embedding Lemma First construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsMoreLast.lean#L5-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsMoreLast.lean#L5-L7

import Mathlib
import Definitions.hex_c5.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsMoreLast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RealEmbeddingLemmaFirst

theorem GlobalTheory.RealEmbeddingLemmaFirst.main : (let d1 : {m n : Type} → Matrix m n ℝ → Matrix m n ℂ := @(fun {m n : Type} (M : Matrix m n ℝ) ↦ Matrix.map M fun (t : ℝ) ↦ (↑t : ℂ)); ∀ {m n k : Type} [inst : Fintype n] (M : Matrix m n ℝ) (N : Matrix n k ℝ), d1 (M * N) = d1 M * d1 N) := by sorry
