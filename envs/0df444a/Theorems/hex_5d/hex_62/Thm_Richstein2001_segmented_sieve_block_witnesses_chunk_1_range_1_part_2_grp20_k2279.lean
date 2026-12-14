-- Prove2me | Theorems.hex_5d.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2279
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2279
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-14T10:33:02.853815+00:00
-- url     : https://prove2.me/theorems/5d6259fb-f600-5c8c-ab09-61a3e854c02f
-- title:
--   Segmented sieve witnesses, blocks 51782780-51782789 (grp20 chunk 2279 of 4000)
-- statement:
--   For every block index $b$ with
--
--   $$
--   51782780\le b<51782790,
--   $$
--
--   every even integer $n$ with $\max(4,10^6 b)\le n\le\min(4\cdot10^{14},10^6(b+1)-1)$ can be written as $n=p+q$ with $p$ a prime, $2\le p\le 5569$, and $q$ a survivor of the sieve by the primes up to $2\cdot10^7$ on $[10^6 b-5569,\ \min(4\cdot10^{14},10^6(b+1)-1)]$ (`GoldbachSieve.survivors`).
--
--   Role: chunk 29 of 50 of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_s46` (blocks 51782500 to 51782999), which is link 46 of 80 of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20` (blocks 51760000 to 51799999); the chunks tile the link's range end to end.
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749, https://doi.org/10.1090/S0025-5718-00-01290-4, Section 2 (the segmented sieve: every even n in a block is p + q with p a small prime and q a sieve survivor); contiguous block-range subgoal of the parent `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_s46`

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp20_k2279 (b : Nat) (hb : b < 400000001)
    (hlo : 51782780 <= b) (hhi : b < 51782790) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
