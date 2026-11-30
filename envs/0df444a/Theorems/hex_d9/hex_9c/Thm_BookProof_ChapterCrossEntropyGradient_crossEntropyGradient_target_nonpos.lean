-- Prove2me | Theorems.hex_d9.hex_9c.Thm_BookProof_ChapterCrossEntropyGradient_crossEntropyGradient_target_nonpos
-- name    : BookProof.ChapterCrossEntropyGradient.crossEntropyGradient_target_nonpos
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T22:24:57.976067+00:00
-- url     : https://prove2.me/theorems/d99c5175-9c0a-4b0f-8413-7ca18f443ec7
-- title:
--   `BookProof.ChapterCrossEntropyGradient.crossEntropyGradient_target_nonpos` {beta : ℝ} (hb : 0 ≤ beta) (s : Fin m → ℝ) (y : Fin m) : crossEntropyGradient beta s y y ≤ 0
-- statement:
--   Prove the following Lean 4 theorem from `ChapterCrossEntropyGradient`.
--
--   `BookProof.ChapterCrossEntropyGradient.crossEntropyGradient_target_nonpos` {beta : ℝ} (hb : 0 ≤ beta) (s : Fin m → ℝ) (y : Fin m) : crossEntropyGradient beta s y y ≤ 0
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterCrossEntropyGradient.crossEntropyGradient_target_nonpos`.

-- Generated from ChapterCrossEntropyGradient.lean — theorem BookProof.ChapterCrossEntropyGradient.crossEntropyGradient_target_nonpos
import Definitions.hex_c8.hex_db.Def_ChapterSoftmaxOrder
import Mathlib
import Definitions.hex_17.hex_e7.Def_ChapterCrossEntropyGradient
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
open BookProof.ChapterSoftmaxSharpness
open BookProof.ChapterCrossEntropyGradient


open scoped BigOperators

noncomputable section


open BookProof.ChapterSoftmaxSharpness BookProof.ChapterSoftmaxOrder

variable {m : ℕ}

theorem BookProof.ChapterCrossEntropyGradient.crossEntropyGradient_target_nonpos {beta : ℝ} (hb : 0 ≤ beta) (s : Fin m → ℝ)
    (y : Fin m) : crossEntropyGradient beta s y y ≤ 0 := by sorry
