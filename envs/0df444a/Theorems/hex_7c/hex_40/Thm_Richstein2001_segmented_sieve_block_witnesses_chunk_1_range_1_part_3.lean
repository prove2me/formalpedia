-- Prove2me | Theorems.hex_7c.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3
-- status  : Proved
-- author  : @Eyal1990
-- created : 2026-09-25T22:20:43.717976+00:00
-- url     : https://prove2.me/theorems/7c40f1ba-fc65-4458-ac51-f832c9bccb7d
-- title:
--   Segmented sieve witnesses, block range 52000000-52999999
-- statement:
--   For every block index b in [52000000,53000000), each even integer n in the corresponding million-integer interval has a representation as a prime p at most 5569 plus a sieve survivor q. This is a contiguous subrange of the finite witness computation underlying Richstein's verification.
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749; contiguous block-range subgoal of the segmented sieve witness computation.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_1_range_1_part_3 (b : Nat) (hb : b < 400000001)
    (hlo : 52000000 <= b) (hhi : b < 53000000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
