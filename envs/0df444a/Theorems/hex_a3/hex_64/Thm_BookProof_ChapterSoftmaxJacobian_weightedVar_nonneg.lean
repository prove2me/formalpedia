-- Prove2me | Theorems.hex_a3.hex_64.Thm_BookProof_ChapterSoftmaxJacobian_weightedVar_nonneg
-- name    : BookProof.ChapterSoftmaxJacobian.weightedVar_nonneg
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T14:34:05.571343+00:00
-- url     : https://prove2.me/theorems/a364ff02-3716-4ad7-a88d-e29cb7e40428
-- title:
--   `BookProof.ChapterSoftmaxJacobian.weightedVar_nonneg` (beta : ℝ) (s x : Fin m → ℝ) (i : Fin m) : 0 ≤ weightedVar beta s x
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSoftmaxJacobian`.
--
--   `BookProof.ChapterSoftmaxJacobian.weightedVar_nonneg` (beta : ℝ) (s x : Fin m → ℝ) (i : Fin m) : 0 ≤ weightedVar beta s x
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterSoftmaxJacobian.weightedVar_nonneg`.

-- Generated from ChapterSoftmaxJacobian.lean — theorem BookProof.ChapterSoftmaxJacobian.weightedVar_nonneg
import Definitions.hex_c8.hex_db.Def_ChapterSoftmaxOrder
import Mathlib
import Definitions.hex_84.hex_39.Def_ChapterSoftmaxJacobian
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
open BookProof.ChapterSoftmaxSharpness
open BookProof.ChapterSoftmaxJacobian


open scoped BigOperators

noncomputable section


open BookProof.ChapterSoftmaxSharpness BookProof.ChapterSoftmaxOrder

variable {m : ℕ}

theorem BookProof.ChapterSoftmaxJacobian.weightedVar_nonneg (beta : ℝ) (s x : Fin m → ℝ) (i : Fin m) :
    0 ≤ weightedVar beta s x := by sorry
