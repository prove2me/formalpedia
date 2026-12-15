-- Prove2me | Theorems.hex_c5.hex_43.Thm_ChalmersZiegler2026_intro_example
-- name    : ChalmersZiegler2026.intro_example
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:26:50.77049+00:00
-- url     : https://prove2.me/theorems/c543eed3-5008-5827-869e-e6f45655f839
-- title:
--   Introductory example: 15 points at mutual distance 14
-- statement:
--   Any two distinct points among the 15 integer points of the introductory 7 x 7 array example are at l1 distance 14.
-- source:
--   L. R. Chalmers and A. S. Ziegler, Kusner's conjecture is false for p = 1: Equilateral sets beyond every linear bound, arXiv:2612.20038 (2026), Introduction

import Definitions.hex_9e.hex_db.Def_ChalmersZiegler2026_Defs
import Mathlib

namespace ChalmersZiegler2026


theorem intro_example : ∀ p p' : Fin 15, p ≠ p' →
    ∑ q, |introPoint p q - introPoint p' q| = 14 := by
  sorry

end ChalmersZiegler2026
