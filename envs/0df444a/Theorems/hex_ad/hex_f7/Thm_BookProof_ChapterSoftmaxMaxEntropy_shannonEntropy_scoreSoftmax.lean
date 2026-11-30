-- Prove2me | Theorems.hex_ad.hex_f7.Thm_BookProof_ChapterSoftmaxMaxEntropy_shannonEntropy_scoreSoftmax
-- name    : BookProof.ChapterSoftmaxMaxEntropy.shannonEntropy_scoreSoftmax
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T14:34:58.301549+00:00
-- url     : https://prove2.me/theorems/adf7986e-77c8-4689-a3af-1327cac1c33e
-- title:
--   `BookProof.ChapterSoftmaxMaxEntropy.shannonEntropy_scoreSoftmax` (beta : ℝ) (s : Fin m → ℝ) (i : Fin m) : shannonEntropy (scoreSoftmax beta s) = logPartition beta s - beta * meanSc
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSoftmaxMaxEntropy`.
--
--   `BookProof.ChapterSoftmaxMaxEntropy.shannonEntropy_scoreSoftmax` (beta : ℝ) (s : Fin m → ℝ) (i : Fin m) : shannonEntropy (scoreSoftmax beta s) = logPartition beta s - beta * meanScore beta s
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterSoftmaxMaxEntropy.shannonEntropy_scoreSoftmax`.

-- Generated from ChapterSoftmaxMaxEntropy.lean — theorem BookProof.ChapterSoftmaxMaxEntropy.shannonEntropy_scoreSoftmax
import Definitions.hex_be.hex_ce.Def_ChapterAttentionEntropy
import Mathlib
import Definitions.hex_7b.hex_97.Def_ChapterSoftmaxMaxEntropy
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
import Definitions.hex_ff.hex_7c.Def_ChapterSoftmaxFluctuation
open BookProof.ChapterSoftmaxSharpness
open BookProof.ChapterSoftmaxMaxEntropy


open scoped BigOperators

noncomputable section


open BookProof.ChapterAttentionEntropy BookProof.ChapterSoftmaxSharpness
open BookProof.ChapterSoftmaxFluctuation

variable {m : ℕ}

theorem BookProof.ChapterSoftmaxMaxEntropy.shannonEntropy_scoreSoftmax (beta : ℝ) (s : Fin m → ℝ) (i : Fin m) :
    shannonEntropy (scoreSoftmax beta s) = logPartition beta s - beta * meanScore beta s := by sorry
