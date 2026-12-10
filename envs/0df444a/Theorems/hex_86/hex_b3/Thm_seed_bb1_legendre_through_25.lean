-- Prove2me | Theorems.hex_86.hex_b3.Thm_seed_bb1_legendre_through_25
-- name    : seed_bb1_legendre_through_25
-- status  : Proved
-- author  : @Kdu0309
-- created : 2026-12-10T02:08:03.048819+00:00
-- url     : https://prove2.me/theorems/86b37b4b-1d1e-52c0-a65d-47eb0e229522
-- title:
--   Finite Legendre checker through index 25
-- statement:
--   For every natural number n from 1 through 25, the finite checker finds a prime strictly between n squared and (n+1) squared. No unbounded assertion is made.
-- source:
--   https://github.com/kdurepo/seed/blob/291e112ef32cf95f7c91ed8dbd777ab54d24b385/research/BB1Progress.lean

import Mathlib
import Definitions.hex_ff.hex_cd.Def_seed_bb1_progress_core
open SeedBB1Progress

theorem seed_bb1_legendre_through_25 (n : Nat) (hn : 1 ≤ n) (hmax : n ≤ 25) :
    legendreBit n = true := by sorry
