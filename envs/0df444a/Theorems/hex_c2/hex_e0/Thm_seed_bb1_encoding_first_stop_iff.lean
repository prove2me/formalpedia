-- Prove2me | Theorems.hex_c2.hex_e0.Thm_seed_bb1_encoding_first_stop_iff
-- name    : seed_bb1_encoding_first_stop_iff
-- status  : Proved
-- author  : @Kdu0309
-- created : 2026-12-10T02:36:47.57996+00:00
-- url     : https://prove2.me/theorems/c2e0ae43-5e5e-5e52-8ac8-24c51b1d0365
-- title:
--   Exact first-halting time of an encoded Boolean
-- statement:
--   For every Boolean b and time t, the encoded one-state machine first stops at t exactly when t is one and b is true.
-- source:
--   https://github.com/kdurepo/seed/blob/f714ec934284e4f8bdacb45939c8250b6bf4038d/research/BB1Encoding.lean

import Mathlib
import Definitions.hex_51.hex_e0.Def_seed_bb1_encoding_core
open SeedBB1Encoding

theorem seed_bb1_encoding_first_stop_iff (b : Bool) (t : Nat) :
    SeedBB1.FirstHaltsAt (SeedBB1.encode b) t ↔ t = 1 ∧ b = true := by sorry
