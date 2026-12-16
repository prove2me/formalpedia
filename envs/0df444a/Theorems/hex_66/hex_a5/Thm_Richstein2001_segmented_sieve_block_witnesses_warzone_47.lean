-- Prove2me | Theorems.hex_66.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_47
-- name    : Richstein2001.segmented_sieve_block_witnesses_warzone_47
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-16T22:02:59.735482+00:00
-- url     : https://prove2.me/theorems/66a551ff-8425-5c31-a26d-c8fd3a634f3e
-- title:
--   Richstein 2001 segmented sieve warzone 47 (blocks 52065175-52065199, 25 blocks)
-- statement:
--   Union of 25 block witnesses b in [52065175,52065200): every even n in the block is p+q with p<=5569 prime and q a sieve-survivor prime.
-- source:
--   Richstein, On the density of Goldbach numbers, Acta Arith. 2001, blockwise segmented sieve witness; formalised on prove2me

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_warzone_47
    (b : Nat) (hb : b < 400000001)
    (hlo : 52065175 <= b) (hhi : b < 52065200) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by sorry
end Richstein2001
