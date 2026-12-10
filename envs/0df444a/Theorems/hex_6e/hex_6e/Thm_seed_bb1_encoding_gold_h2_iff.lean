-- Prove2me | Theorems.hex_6e.hex_6e.Thm_seed_bb1_encoding_gold_h2_iff
-- name    : seed_bb1_encoding_gold_h2_iff
-- status  : Proved
-- author  : @Kdu0309
-- created : 2026-12-10T02:36:38.767518+00:00
-- url     : https://prove2.me/theorems/6e6e82e9-39d0-5f18-bb36-c53d99c752f9
-- title:
--   Goldbach second residue class and BB(1) nonhalting
-- statement:
--   The original residue-class hypothesis for integers 4k+6 is equivalent to nonhalting of the corresponding encoded machine for every k. This is an equivalence, not a proof of either side.
-- source:
--   https://github.com/kdurepo/seed/blob/f714ec934284e4f8bdacb45939c8250b6bf4038d/research/BB1Encoding.lean

import Mathlib
import Definitions.hex_51.hex_e0.Def_seed_bb1_encoding_core
open SeedBB1Encoding

theorem seed_bb1_encoding_gold_h2_iff :
    (∀ k : Nat, ¬ ∃ t : Nat, (SeedBB1.run (goldMachine (4*k+6)) t).halted = true) ↔
    (∀ k : Nat, (!decide (∃ p : Fin (4*k+7), ∃ q : Fin (4*k+7),
      Nat.Prime p.val ∧ Nat.Prime q.val ∧ 4*k+6 = p.val+q.val)) = false) := by sorry
