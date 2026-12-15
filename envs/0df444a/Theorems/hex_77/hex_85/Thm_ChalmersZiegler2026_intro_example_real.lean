-- Prove2me | Theorems.hex_77.hex_85.Thm_ChalmersZiegler2026_intro_example_real
-- name    : ChalmersZiegler2026.intro_example_real
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:27:03.709757+00:00
-- url     : https://prove2.me/theorems/7785351c-3525-55d7-9755-7c0859730526
-- title:
--   Introductory example after division by 14
-- statement:
--   The 15 introductory points divided by 14 are 15 distinct points of R^51, pairwise at l1 distance 1.
-- source:
--   L. R. Chalmers and A. S. Ziegler, Kusner's conjecture is false for p = 1: Equilateral sets beyond every linear bound, arXiv:2612.20038 (2026), Introduction

import Definitions.hex_9e.hex_db.Def_ChalmersZiegler2026_Defs
import Mathlib

namespace ChalmersZiegler2026


theorem intro_example_real :
    (Finset.univ.image (fun p : Fin 15 => fun q : Fin 51 => (introPoint p q : ℝ) / 14)).card = 15 ∧
      IsL1Equilateral (Finset.univ.image
        (fun p : Fin 15 => fun q : Fin 51 => (introPoint p q : ℝ) / 14)) := by
  sorry

end ChalmersZiegler2026
