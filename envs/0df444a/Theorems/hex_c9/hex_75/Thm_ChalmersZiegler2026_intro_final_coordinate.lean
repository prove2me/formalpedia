-- Prove2me | Theorems.hex_c9.hex_75.Thm_ChalmersZiegler2026_intro_final_coordinate
-- name    : ChalmersZiegler2026.intro_final_coordinate
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:27:14.298824+00:00
-- url     : https://prove2.me/theorems/c975c007-7765-522d-8c31-35de1302f812
-- title:
--   Introductory example: the final coordinate contributes 16 > n - 1
-- statement:
--   Over the 105 unordered pairs, the final coordinate of the example contributes 224 = 16 * 14, i.e. 16 > 14 = n - 1 after division by 14.
-- source:
--   L. R. Chalmers and A. S. Ziegler, Kusner's conjecture is false for p = 1: Equilateral sets beyond every linear bound, arXiv:2612.20038 (2026), Introduction

import Definitions.hex_9e.hex_db.Def_ChalmersZiegler2026_Defs
import Mathlib

namespace ChalmersZiegler2026


theorem intro_final_coordinate :
    (∑ p : Fin 15, ∑ p' : Fin 15,
      if p < p' then |introPoint p 50 - introPoint p' 50| else 0) = 16 * 14 := by
  sorry

end ChalmersZiegler2026
