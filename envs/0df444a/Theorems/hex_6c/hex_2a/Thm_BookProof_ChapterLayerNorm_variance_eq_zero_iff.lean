-- Prove2me | Theorems.hex_6c.hex_2a.Thm_BookProof_ChapterLayerNorm_variance_eq_zero_iff
-- name    : BookProof.ChapterLayerNorm.variance_eq_zero_iff
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T12:24:09.183017+00:00
-- url     : https://prove2.me/theorems/6c2acc6e-42c8-454d-aef9-ff80bbbb8492
-- title:
--   `BookProof.ChapterLayerNorm.variance_eq_zero_iff` (hd : 0 < d) (x : Fin d → ℝ) : variance x = 0 ↔ ∀ i, x i = mean x
-- statement:
--   Prove the following Lean 4 theorem from `ChapterLayerNorm`.
--
--   `BookProof.ChapterLayerNorm.variance_eq_zero_iff` (hd : 0 < d) (x : Fin d → ℝ) : variance x = 0 ↔ ∀ i, x i = mean x
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterLayerNorm.variance_eq_zero_iff`.

-- Generated from ChapterLayerNorm.lean — theorem BookProof.ChapterLayerNorm.variance_eq_zero_iff
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
import Definitions.hex_c8.hex_db.Def_ChapterSoftmaxOrder
import Mathlib
import Definitions.hex_b2.hex_4b.Def_ChapterLayerNorm
import Definitions.hex_5e.hex_75.Def_ChapterTotalVariance
open ChapterTotalVariance
open BookProof.ChapterLayerNorm


open scoped BigOperators

noncomputable section


open BookProof.ChapterSoftmaxSharpness BookProof.ChapterSoftmaxOrder

variable {d : ℕ}

theorem BookProof.ChapterLayerNorm.variance_eq_zero_iff (hd : 0 < d) (x : Fin d → ℝ) :
    variance x = 0 ↔ ∀ i, x i = mean x := by sorry
