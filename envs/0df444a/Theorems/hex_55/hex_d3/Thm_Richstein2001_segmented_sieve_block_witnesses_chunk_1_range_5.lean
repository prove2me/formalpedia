-- Prove2me | Theorems.hex_55.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_5
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_5
-- status  : Open
-- author  : @Eyal1990
-- created : 2026-09-25T22:07:18.075045+00:00
-- url     : https://prove2.me/theorems/55d3d8f2-9a8b-4b28-8d20-63f118bdf363
-- title:
--   Segmented sieve witnesses, block range 90000000-99999999
-- statement:
--   For every block index b in [90000000,100000000), and every even integer n in the corresponding interval, there are a prime p at most 5569 and a sieve survivor q in the specified range such that n = p + q. This is one contiguous subrange of the finite witness computation for Richstein's Goldbach verification.
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749; contiguous block-range subgoal of the segmented sieve witness computation.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001

theorem segmented_sieve_block_witnesses_chunk_1_range_5 (b : Nat) (hb : b < 400000001)
    (hlo : 90000000 <= b) (hhi : b < 100000000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry

end Richstein2001
