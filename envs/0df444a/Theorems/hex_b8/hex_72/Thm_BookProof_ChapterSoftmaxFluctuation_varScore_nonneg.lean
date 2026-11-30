-- Prove2me | Theorems.hex_b8.hex_72.Thm_BookProof_ChapterSoftmaxFluctuation_varScore_nonneg
-- name    : BookProof.ChapterSoftmaxFluctuation.varScore_nonneg
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T14:17:00.876925+00:00
-- url     : https://prove2.me/theorems/b8720589-3ef9-459d-b4c8-1d89b0fa534a
-- title:
--   `BookProof.ChapterSoftmaxFluctuation.varScore_nonneg` (beta : ℝ) (s : Fin m → ℝ) : 0 ≤ varScore beta s
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSoftmaxFluctuation`.
--
--   `BookProof.ChapterSoftmaxFluctuation.varScore_nonneg` (beta : ℝ) (s : Fin m → ℝ) : 0 ≤ varScore beta s
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterSoftmaxFluctuation.varScore_nonneg`.

-- Generated from ChapterSoftmaxFluctuation.lean — theorem BookProof.ChapterSoftmaxFluctuation.varScore_nonneg
import Definitions.hex_c8.hex_db.Def_ChapterSoftmaxOrder
import Mathlib
import Definitions.hex_ff.hex_7c.Def_ChapterSoftmaxFluctuation
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
open BookProof.ChapterSoftmaxSharpness
open BookProof.ChapterSoftmaxFluctuation


open scoped BigOperators

noncomputable section


open BookProof.ChapterSoftmaxSharpness BookProof.ChapterSoftmaxOrder

variable {m : ℕ}

theorem BookProof.ChapterSoftmaxFluctuation.varScore_nonneg (beta : ℝ) (s : Fin m → ℝ) : 0 ≤ varScore beta s := by sorry
