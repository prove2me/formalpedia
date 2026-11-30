-- Prove2me | Theorems.hex_c2.hex_d2.Thm_BookProof_ChapterAttentionOutput_headOutput_zero
-- name    : BookProof.ChapterAttentionOutput.headOutput_zero
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T18:33:46.402995+00:00
-- url     : https://prove2.me/theorems/c2d2cfe8-e784-4e0b-a5d7-3b9a39f397fa
-- title:
--   `BookProof.ChapterAttentionOutput.headOutput_zero` (s : Fin m → ℝ) (v : Fin m → E) : headOutput 0 s v = ((m : ℝ))⁻¹ • ∑ j, v j
-- statement:
--   Prove the following Lean 4 theorem from `ChapterAttentionOutput`.
--
--   `BookProof.ChapterAttentionOutput.headOutput_zero` (s : Fin m → ℝ) (v : Fin m → E) : headOutput 0 s v = ((m : ℝ))⁻¹ • ∑ j, v j
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterAttentionOutput.headOutput_zero`.

-- Generated from ChapterAttentionOutput.lean — theorem BookProof.ChapterAttentionOutput.headOutput_zero
import Definitions.hex_c8.hex_db.Def_ChapterSoftmaxOrder
import Mathlib
import Definitions.hex_63.hex_08.Def_ChapterAttentionOutput
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
open BookProof.ChapterSoftmaxSharpness
open BookProof.ChapterAttentionOutput


open scoped BigOperators

open Filter Topology

noncomputable section


open BookProof.ChapterSoftmaxSharpness BookProof.ChapterSoftmaxOrder

variable {m n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem BookProof.ChapterAttentionOutput.headOutput_zero (s : Fin m → ℝ) (v : Fin m → E) :
    headOutput 0 s v = ((m : ℝ))⁻¹ • ∑ j, v j := by sorry
