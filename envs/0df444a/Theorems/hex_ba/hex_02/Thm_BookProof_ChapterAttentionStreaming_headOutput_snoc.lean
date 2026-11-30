-- Prove2me | Theorems.hex_ba.hex_02.Thm_BookProof_ChapterAttentionStreaming_headOutput_snoc
-- name    : BookProof.ChapterAttentionStreaming.headOutput_snoc
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T18:51:38.743908+00:00
-- url     : https://prove2.me/theorems/ba02611e-5093-452b-a968-9d0ae31b63c4
-- title:
--   `BookProof.ChapterAttentionStreaming.headOutput_snoc` (beta sn : ℝ) (s : Fin m → ℝ) (vn : E) (v : Fin m → E) : headOutput beta (Fin.snoc s sn) (Fin.snoc v vn) = (1 - newWeight beta
-- statement:
--   Prove the following Lean 4 theorem from `ChapterAttentionStreaming`.
--
--   `BookProof.ChapterAttentionStreaming.headOutput_snoc` (beta sn : ℝ) (s : Fin m → ℝ) (vn : E) (v : Fin m → E) : headOutput beta (Fin.snoc s sn) (Fin.snoc v vn) = (1 - newWeight beta sn s) • headOutput beta s v + newWeight beta sn s • vn
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterAttentionStreaming.headOutput_snoc`.

-- Generated from ChapterAttentionStreaming.lean — theorem BookProof.ChapterAttentionStreaming.headOutput_snoc
import Definitions.hex_c8.hex_db.Def_ChapterSoftmaxOrder
import Mathlib
import Definitions.hex_14.hex_64.Def_ChapterAttentionStreaming
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
import Definitions.hex_63.hex_08.Def_ChapterAttentionOutput
open BookProof.ChapterSoftmaxSharpness
open BookProof.ChapterAttentionStreaming


open scoped BigOperators

noncomputable section


open BookProof.ChapterSoftmaxSharpness BookProof.ChapterSoftmaxOrder
open BookProof.ChapterAttentionOutput

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem BookProof.ChapterAttentionStreaming.headOutput_snoc (beta sn : ℝ) (s : Fin m → ℝ) (vn : E) (v : Fin m → E) :
    headOutput beta (Fin.snoc s sn) (Fin.snoc v vn)
      = (1 - newWeight beta sn s) • headOutput beta s v + newWeight beta sn s • vn := by sorry
