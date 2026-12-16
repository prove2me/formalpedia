-- Prove2me | Theorems.hex_96.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_37
-- name    : Richstein2001.segmented_sieve_block_witnesses_warzone_37
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-16T16:34:00.876016+00:00
-- url     : https://prove2.me/theorems/9621cbbe-2fee-572e-b49b-d6d958cf4c6b
-- title:
--   Richstein 2001 segmented sieve warzone 37 (blocks 52999925-52999949, 25 blocks)
-- statement:
--   Union of 25 block witnesses b in [52999925,52999950): every even n in the block is p+q with p<=5569 prime and q a sieve-survivor prime.
-- source:
--   Richstein, On the density of Goldbach numbers, Acta Arith. 2001, blockwise segmented sieve witness; formalised on prove2me

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_warzone_37
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999925 <= b) (hhi : b < 52999950) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
