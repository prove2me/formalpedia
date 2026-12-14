-- Prove2me | Theorems.hex_ba.hex_21.Thm_GaspariniIacopetta2026_lemma_1
-- name    : GaspariniIacopetta2026.lemma_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:02:06.841048+00:00
-- url     : https://prove2.me/theorems/ba210f6a-87f5-528f-a9bc-c2c514585e8a
-- title:
--   Lemma 1: conditioning on success enlarges the distance by at most 1/max(q, q~)
-- statement:
--   For distributions at total variation delta and a substochastic success map with success probabilities q, q~ > 0, the normalized outputs are within min(1, delta/max(q, q~)).
-- source:
--   A. Gasparini, D. Iacopetta, Classical checkpoints in quantum reasoning: tight bounds on restart cost and reliability, arXiv:2612.07470 (2026), Lemma 1, classical form

import Definitions.hex_5b.hex_07.Def_GaspariniIacopetta2026_Defs
import Mathlib

namespace GaspariniIacopetta2026

open Finset

theorem lemma_1 {ι κ : Type*} [Fintype ι] [Fintype κ] {P Q : ι → ℝ}
    (hP : IsDist P) (hQ : IsDist Q) {S : ι → κ → ℝ} (hS : IsSubstochastic S)
    (hq : 0 < ∑ y, applyMap S P y) (hq' : 0 < ∑ y, applyMap S Q y) :
    tv (fun y => applyMap S P y / ∑ y, applyMap S P y)
        (fun y => applyMap S Q y / ∑ y, applyMap S Q y)
      ≤ min 1 (tv P Q / max (∑ y, applyMap S P y) (∑ y, applyMap S Q y)) := by
  sorry

end GaspariniIacopetta2026
