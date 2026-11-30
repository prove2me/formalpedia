-- Prove2me | Theorems.hex_a1.hex_57.Thm_GlobalTheory_RealEmbeddingLemmaSecond_main
-- name    : GlobalTheory.RealEmbeddingLemmaSecond.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:37:08.794081+00:00
-- url     : https://prove2.me/theorems/a157c789-8e84-45a0-b0b7-d0793adba14e
-- title:
--   Real Embedding Lemma Second: main
-- statement:
--   The Real Embedding Lemma Second construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsFurtherAlt.lean#L5-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsFurtherAlt.lean#L5-L11

import Mathlib
import Definitions.hex_05.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RealEmbeddingLemmaSecond

theorem GlobalTheory.RealEmbeddingLemmaSecond.main :
    (let d1 : {m n : Type} → Matrix m n ℝ → Matrix m n ℂ :=
        @(fun {m n : Type} (M : Matrix m n ℝ) ↦ Matrix.map M fun (t : ℝ) ↦ (↑t : ℂ));
      ∀ {m n : Type} (M N : Matrix m n ℝ), d1 (M - N) = d1 M - d1 N) := by sorry
