-- Prove2me | Theorems.hex_ac.hex_71.Thm_BookProof_ChapterAttentionMixing_l1dist_pushIter_le
-- name    : BookProof.ChapterAttentionMixing.l1dist_pushIter_le
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T13:08:48.291694+00:00
-- url     : https://prove2.me/theorems/ac719d43-00e7-4cd9-9c26-bb58f7a7b9fc
-- title:
--   `BookProof.ChapterAttentionMixing.l1dist_pushIter_le` {P : Fin m → Fin m → ℝ} {p q : Fin m → ℝ} {eps : ℝ} (hP : IsStochastic P) (hmin : ∀ i j, eps ≤ P i j) (hp : IsProb p) (hq : Is
-- statement:
--   Prove the following Lean 4 theorem from `ChapterAttentionMixing`.
--
--   `BookProof.ChapterAttentionMixing.l1dist_pushIter_le` {P : Fin m → Fin m → ℝ} {p q : Fin m → ℝ} {eps : ℝ} (hP : IsStochastic P) (hmin : ∀ i j, eps ≤ P i j) (hp : IsProb p) (hq : IsProb q) (n : ℕ) : l1dist (pushIter P n p) (pushIter P n q) ≤ (1 - m * eps) ^ n * l1dist p q
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterAttentionMixing.l1dist_pushIter_le`.

-- Generated from ChapterAttentionMixing.lean — theorem BookProof.ChapterAttentionMixing.l1dist_pushIter_le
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

theorem BookProof.ChapterAttentionMixing.l1dist_pushIter_le {P : Fin m → Fin m → ℝ} {p q : Fin m → ℝ} {eps : ℝ}
    (hP : IsStochastic P) (hmin : ∀ i j, eps ≤ P i j) (hp : IsProb p) (hq : IsProb q)
    (n : ℕ) :
    l1dist (pushIter P n p) (pushIter P n q) ≤ (1 - m * eps) ^ n * l1dist p q := by sorry
