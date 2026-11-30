-- Prove2me | Theorems.hex_d4.hex_d8.Thm_BookProof_ChapterSoftmaxMaxEntropy_shannonEntropy_le_of_meanScore_eq
-- name    : BookProof.ChapterSoftmaxMaxEntropy.shannonEntropy_le_of_meanScore_eq
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T20:09:51.055009+00:00
-- url     : https://prove2.me/theorems/d4d8c901-9aca-4197-a20d-ff6d8398dec5
-- title:
--   `BookProof.ChapterSoftmaxMaxEntropy.shannonEntropy_le_of_meanScore_eq` (beta : ℝ) (s : Fin m → ℝ) (i : Fin m) {p : Fin m → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hpsum : ∑ j, p j = 1) (hmean : ∑
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSoftmaxMaxEntropy`.
--
--   `BookProof.ChapterSoftmaxMaxEntropy.shannonEntropy_le_of_meanScore_eq` (beta : ℝ) (s : Fin m → ℝ) (i : Fin m) {p : Fin m → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hpsum : ∑ j, p j = 1) (hmean : ∑ j, p j * s j = meanScore beta s) : shannonEntropy p ≤ shannonEntropy (scoreSoftmax beta s)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterSoftmaxMaxEntropy.shannonEntropy_le_of_meanScore_eq`.

-- Generated from ChapterSoftmaxMaxEntropy.lean — theorem BookProof.ChapterSoftmaxMaxEntropy.shannonEntropy_le_of_meanScore_eq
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

theorem BookProof.ChapterSoftmaxMaxEntropy.shannonEntropy_le_of_meanScore_eq (beta : ℝ) (s : Fin m → ℝ) (i : Fin m)
    {p : Fin m → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hpsum : ∑ j, p j = 1)
    (hmean : ∑ j, p j * s j = meanScore beta s) :
    shannonEntropy p ≤ shannonEntropy (scoreSoftmax beta s) := by sorry
