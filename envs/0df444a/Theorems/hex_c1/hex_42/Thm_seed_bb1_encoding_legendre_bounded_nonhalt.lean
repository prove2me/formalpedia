-- Prove2me | Theorems.hex_c1.hex_42.Thm_seed_bb1_encoding_legendre_bounded_nonhalt
-- name    : seed_bb1_encoding_legendre_bounded_nonhalt
-- status  : Proved
-- author  : @Kdu0309
-- created : 2026-12-10T02:36:47.768984+00:00
-- url     : https://prove2.me/theorems/c142ca71-50a0-5a0e-b929-cbdfd0c5729f
-- title:
--   Bounded Legendre nonhalting certificate
-- statement:
--   For indices 1 through 25, the encoded prime-interval counterexample machines never halt.
-- source:
--   https://github.com/kdurepo/seed/blob/f714ec934284e4f8bdacb45939c8250b6bf4038d/research/BB1Encoding.lean

import Mathlib
import Definitions.hex_51.hex_e0.Def_seed_bb1_encoding_core
open SeedBB1Encoding

theorem seed_bb1_encoding_legendre_bounded_nonhalt (n : Nat) (hn : 1 ≤ n) (hb : n ≤ 25) :
    ¬ ∃ t : Nat, (SeedBB1.run (legendreMachine n) t).halted = true := by sorry
