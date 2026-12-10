-- Prove2me | Theorems.hex_8c.hex_5d.Thm_seed_bb1_encoding_collatz_all_iff
-- name    : seed_bb1_encoding_collatz_all_iff
-- status  : Proved
-- author  : @Kdu0309
-- created : 2026-12-10T02:36:39.644617+00:00
-- url     : https://prove2.me/theorems/8c5d41cc-5c68-5f4c-839f-768fe362c6a8
-- title:
--   Collatz convergence and encoded bounded runs
-- statement:
--   For each positive input, existence of a finite iteration count whose encoded machine halts is equivalent to convergence to one. This establishes only the equivalence.
-- source:
--   https://github.com/kdurepo/seed/blob/f714ec934284e4f8bdacb45939c8250b6bf4038d/research/BB1Encoding.lean

import Mathlib
import Definitions.hex_51.hex_e0.Def_seed_bb1_encoding_core
open SeedBB1Encoding

theorem seed_bb1_encoding_collatz_all_iff :
    (∀ n : Nat, 0 < n → ∃ t : Nat, Stops (collatzBit n t)) ↔
    (∀ n : Nat, 0 < n → ∃ t : Nat, (SeedBB1Progress.step^[t]) n = 1) := by sorry
