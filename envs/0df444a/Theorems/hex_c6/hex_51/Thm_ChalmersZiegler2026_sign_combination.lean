-- Prove2me | Theorems.hex_c6.hex_51.Thm_ChalmersZiegler2026_sign_combination
-- name    : ChalmersZiegler2026.sign_combination
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:28:52.098264+00:00
-- url     : https://prove2.me/theorems/c6513310-f9b3-5631-8959-02fa4698e8e2
-- title:
--   The correction functions g_+ and g_- are signs
-- statement:
--   If a, b, c, d are signs with a b = c d, then (a - b + (c + d))/2 and (a - b - (c + d))/2 are signs.
-- source:
--   L. R. Chalmers and A. S. Ziegler, Kusner's conjecture is false for p = 1: Equilateral sets beyond every linear bound, arXiv:2612.20038 (2026), Proof of Proposition 2.1

import Definitions.hex_9e.hex_db.Def_ChalmersZiegler2026_Defs
import Mathlib

namespace ChalmersZiegler2026


theorem sign_combination (a b c d : ℝ) (ha : IsSign a) (hb : IsSign b) (hc : IsSign c)
    (hd : IsSign d) (h : a * b = c * d) :
    IsSign ((a - b + (c + d)) / 2) ∧ IsSign ((a - b - (c + d)) / 2) := by
  sorry

end ChalmersZiegler2026
