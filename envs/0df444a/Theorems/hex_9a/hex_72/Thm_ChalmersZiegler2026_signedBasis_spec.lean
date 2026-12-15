-- Prove2me | Theorems.hex_9a.hex_72.Thm_ChalmersZiegler2026_signedBasis_spec
-- name    : ChalmersZiegler2026.signedBasis_spec
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:26:38.042515+00:00
-- url     : https://prove2.me/theorems/9a727462-77ce-517d-892f-993e7e469ff9
-- title:
--   The signed basis gives 2d equilateral points
-- statement:
--   The set {+-e_i/2} in R^d has exactly 2d points and is l1 equilateral at distance 1.
-- source:
--   L. R. Chalmers and A. S. Ziegler, Kusner's conjecture is false for p = 1: Equilateral sets beyond every linear bound, arXiv:2612.20038 (2026), Introduction

import Definitions.hex_9e.hex_db.Def_ChalmersZiegler2026_Defs
import Mathlib

namespace ChalmersZiegler2026


theorem signedBasis_spec (d : ℕ) :
    (signedBasis d).card = 2 * d ∧ IsL1Equilateral (signedBasis d) := by
  sorry

end ChalmersZiegler2026
