-- Prove2me | Theorems.hex_ce.hex_26.Thm_BookProof_ChapterAttentionMixture_shannonEntropy_eq_sum_negMulLog
-- name    : BookProof.ChapterAttentionMixture.shannonEntropy_eq_sum_negMulLog
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T18:31:24.171388+00:00
-- url     : https://prove2.me/theorems/ce265010-70d7-4099-bde4-a5bce4516e44
-- title:
--   `BookProof.ChapterAttentionMixture.shannonEntropy_eq_sum_negMulLog` (p : Fin m → ℝ) : shannonEntropy p = ∑ j, Real.negMulLog (p j)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterAttentionMixture`.
--
--   `BookProof.ChapterAttentionMixture.shannonEntropy_eq_sum_negMulLog` (p : Fin m → ℝ) : shannonEntropy p = ∑ j, Real.negMulLog (p j)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterAttentionMixture.shannonEntropy_eq_sum_negMulLog`.

-- Generated from ChapterAttentionMixture.lean — theorem BookProof.ChapterAttentionMixture.shannonEntropy_eq_sum_negMulLog
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
import Definitions.hex_c8.hex_db.Def_ChapterSoftmaxOrder
import Mathlib
import Definitions.hex_e5.hex_75.Def_ChapterAttentionMixture
import Definitions.hex_be.hex_ce.Def_ChapterAttentionEntropy
open BookProof.ChapterAttentionMixture


open scoped BigOperators

noncomputable section


open BookProof.ChapterSoftmaxSharpness BookProof.ChapterSoftmaxOrder
open BookProof.ChapterAttentionEntropy

variable {m H : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem BookProof.ChapterAttentionMixture.shannonEntropy_eq_sum_negMulLog (p : Fin m → ℝ) :
    shannonEntropy p = ∑ j, Real.negMulLog (p j) := by sorry
