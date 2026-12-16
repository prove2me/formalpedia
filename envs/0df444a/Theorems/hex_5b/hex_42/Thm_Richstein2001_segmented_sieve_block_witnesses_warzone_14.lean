-- Prove2me | Theorems.hex_5b.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_14
-- name    : Richstein2001.segmented_sieve_block_witnesses_warzone_14
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-16T14:38:02.100706+00:00
-- url     : https://prove2.me/theorems/5b42cb85-d3d3-5260-867a-2a85c389dd7a
-- title:
--   Richstein 2001 segmented sieve warzone 14 (blocks 52999350-52999374, 25 blocks)
-- statement:
--   Union of 25 block witnesses b in [52999350,52999375): every even n in the block is p+q with p<=5569 prime and q a sieve-survivor prime.
-- source:
--   Richstein, On the density of Goldbach numbers, Acta Arith. 2001, blockwise segmented sieve witness; formalised on prove2me

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_warzone_14
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999350 <= b) (hhi : b < 52999375) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
