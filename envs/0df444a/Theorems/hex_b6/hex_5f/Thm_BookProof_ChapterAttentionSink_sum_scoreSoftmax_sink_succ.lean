-- Prove2me | Theorems.hex_b6.hex_5f.Thm_BookProof_ChapterAttentionSink_sum_scoreSoftmax_sink_succ
-- name    : BookProof.ChapterAttentionSink.sum_scoreSoftmax_sink_succ
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T18:45:57.99459+00:00
-- url     : https://prove2.me/theorems/b65f6810-52ba-41d5-b52d-848b5bc81669
-- title:
--   `BookProof.ChapterAttentionSink.sum_scoreSoftmax_sink_succ` (beta s0 : ℝ) (s : Fin m → ℝ) (i : Fin m) : ∑ j : Fin m, scoreSoftmax beta (Fin.cons s0 s) j.succ = 1 - sinkWeight beta
-- statement:
--   Prove the following Lean 4 theorem from `ChapterAttentionSink`.
--
--   `BookProof.ChapterAttentionSink.sum_scoreSoftmax_sink_succ` (beta s0 : ℝ) (s : Fin m → ℝ) (i : Fin m) : ∑ j : Fin m, scoreSoftmax beta (Fin.cons s0 s) j.succ = 1 - sinkWeight beta s0 s
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterAttentionSink.sum_scoreSoftmax_sink_succ`.

-- Generated from ChapterAttentionSink.lean — theorem BookProof.ChapterAttentionSink.sum_scoreSoftmax_sink_succ
import Definitions.hex_72.hex_c8.Def_ChapterObservableExpectation
import Mathlib
import Definitions.hex_0c.hex_c4.Def_ChapterAttentionSink
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
open BookProof.ChapterSoftmaxSharpness
open BookProof.ChapterAttentionSink


open scoped BigOperators

noncomputable section


open BookProof.ChapterObservableExpectation BookProof.ChapterSoftmaxSharpness

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem BookProof.ChapterAttentionSink.sum_scoreSoftmax_sink_succ (beta s0 : ℝ) (s : Fin m → ℝ) (i : Fin m) :
    ∑ j : Fin m, scoreSoftmax beta (Fin.cons s0 s) j.succ = 1 - sinkWeight beta s0 s := by sorry
