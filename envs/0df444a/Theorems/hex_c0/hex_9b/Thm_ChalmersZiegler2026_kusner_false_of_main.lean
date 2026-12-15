-- Prove2me | Theorems.hex_c0.hex_9b.Thm_ChalmersZiegler2026_kusner_false_of_main
-- name    : ChalmersZiegler2026.kusner_false_of_main
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:30:38.935096+00:00
-- url     : https://prove2.me/theorems/c09b8db5-028f-556a-8f14-d6542234cf43
-- title:
--   Theorem 1.1 with r = 2 disproves Kusner's conjecture
-- statement:
--   If Theorem 1.1 holds then some d > 0 carries an l1 equilateral set with more than 2d points.
-- source:
--   L. R. Chalmers and A. S. Ziegler, Kusner's conjecture is false for p = 1: Equilateral sets beyond every linear bound, arXiv:2612.20038 (2026), Introduction

import Definitions.hex_9e.hex_db.Def_ChalmersZiegler2026_Defs
import Mathlib

namespace ChalmersZiegler2026


theorem kusner_false_of_main
    (h : ∀ r : ℕ, ∃ d : ℕ, 0 < d ∧ ∃ A : Finset (Fin d → ℝ),
      A.card = r * d + 1 ∧ IsL1Equilateral A) :
    ∃ d : ℕ, 0 < d ∧ ∃ A : Finset (Fin d → ℝ), IsL1Equilateral A ∧ 2 * d < A.card := by
  sorry

end ChalmersZiegler2026
