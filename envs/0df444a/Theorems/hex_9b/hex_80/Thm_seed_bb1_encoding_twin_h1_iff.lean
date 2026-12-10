-- Prove2me | Theorems.hex_9b.hex_80.Thm_seed_bb1_encoding_twin_h1_iff
-- name    : seed_bb1_encoding_twin_h1_iff
-- status  : Proved
-- author  : @Kdu0309
-- created : 2026-12-10T02:36:41.549908+00:00
-- url     : https://prove2.me/theorems/9b803fc3-3e7f-530c-91f5-f44d0e78fb35
-- title:
--   Twin-prime sieve candidate count and machine count
-- statement:
--   Unboundedness of the original finite candidate count is equivalent to unboundedness of the number of encoded machines that halt at one transition. Neither unbounded assertion is established.
-- source:
--   https://github.com/kdurepo/seed/blob/f714ec934284e4f8bdacb45939c8250b6bf4038d/research/BB1Encoding.lean

import Mathlib
import Definitions.hex_51.hex_e0.Def_seed_bb1_encoding_core
open SeedBB1Encoding

theorem seed_bb1_encoding_twin_h1_iff :
    (∀ K : Nat, ∃ X : Nat, K ≤ machineCount candidateBit X) ↔
    (∀ K : Nat, ∃ X : Nat, K ≤ SeedBB1Progress.candidateCount X) := by sorry
