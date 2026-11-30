-- Prove2me | Theorems.hex_ac.hex_8e.Thm_BookProof_ChapterAttentionMixing_pushIter_isProb
-- name    : BookProof.ChapterAttentionMixing.pushIter_isProb
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T13:08:16.358037+00:00
-- url     : https://prove2.me/theorems/ac8e2446-ebca-46cc-9b6a-cf8c71a06638
-- title:
--   `BookProof.ChapterAttentionMixing.pushIter_isProb` {P : Fin m → Fin m → ℝ} {p : Fin m → ℝ} (hP : IsStochastic P) (hp : IsProb p) (n : ℕ) : IsProb (pushIter P n p)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterAttentionMixing`.
--
--   `BookProof.ChapterAttentionMixing.pushIter_isProb` {P : Fin m → Fin m → ℝ} {p : Fin m → ℝ} (hP : IsStochastic P) (hp : IsProb p) (n : ℕ) : IsProb (pushIter P n p)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterAttentionMixing.pushIter_isProb`.

-- Generated from ChapterAttentionMixing.lean — theorem BookProof.ChapterAttentionMixing.pushIter_isProb
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
import Definitions.hex_c8.hex_db.Def_ChapterSoftmaxOrder
import Mathlib
import Definitions.hex_a1.hex_90.Def_ChapterAttentionMixing
import Definitions.hex_40.hex_84.Def_ChapterDutchBook
import Definitions.hex_b5.hex_45.Def_ChapterAttentionMarkov
open BookProof.ChapterAttentionMixing


open scoped BigOperators

open Filter Topology

noncomputable section


open BookProof.ChapterSoftmaxSharpness BookProof.ChapterSoftmaxOrder
open BookProof.ChapterAttentionMarkov

variable {m : ℕ}

theorem BookProof.ChapterAttentionMixing.pushIter_isProb {P : Fin m → Fin m → ℝ} {p : Fin m → ℝ} (hP : IsStochastic P)
    (hp : IsProb p) (n : ℕ) : IsProb (pushIter P n p) := by sorry
