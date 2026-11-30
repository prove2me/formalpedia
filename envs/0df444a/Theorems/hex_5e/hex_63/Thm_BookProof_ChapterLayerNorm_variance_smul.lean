-- Prove2me | Theorems.hex_5e.hex_63.Thm_BookProof_ChapterLayerNorm_variance_smul
-- name    : BookProof.ChapterLayerNorm.variance_smul
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T12:25:53.995285+00:00
-- url     : https://prove2.me/theorems/5e6382e4-dd34-4881-88de-cff3ac340813
-- title:
--   `BookProof.ChapterLayerNorm.variance_smul` (a : ℝ) (x : Fin d → ℝ) : variance (fun i => a * x i) = a ^ 2 * variance x
-- statement:
--   Prove the following Lean 4 theorem from `ChapterLayerNorm`.
--
--   `BookProof.ChapterLayerNorm.variance_smul` (a : ℝ) (x : Fin d → ℝ) : variance (fun i => a * x i) = a ^ 2 * variance x
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterLayerNorm.variance_smul`.

-- Generated from ChapterLayerNorm.lean — theorem BookProof.ChapterLayerNorm.variance_smul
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

theorem BookProof.ChapterLayerNorm.variance_smul (a : ℝ) (x : Fin d → ℝ) :
    variance (fun i => a * x i) = a ^ 2 * variance x := by sorry
