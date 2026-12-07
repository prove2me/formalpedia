-- Prove2me | Theorems.hex_ab.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k4380
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k4380
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-07T05:02:55.970029+00:00
-- url     : https://prove2.me/theorems/ab03400d-5f72-5009-ad26-b39a0cb35df9
-- title:
--   Segmented sieve witnesses, blocks 50994290-50994299 (grp20 chunk 4380 of 4950)
-- statement:
--   For every block index $b$ with
--
--   $$
--   50994290\le b<50994300,
--   $$
--
--   every even integer $n$ with $\max(4,10^6 b)\le n\le\min(4\cdot10^{14},10^6(b+1)-1)$ can be written as $n=p+q$ with $p$ a prime, $2\le p\le 5569$, and $q$ a survivor of the sieve by the primes up to $2\cdot10^7$ on $[10^6 b-5569,\ \min(4\cdot10^{14},10^6(b+1)-1)]$ (`GoldbachSieve.survivors`).
--
--   Role: chunk 30 of 50 of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_s88` (blocks 50994000 to 50994499), which is link 88 of 99 of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20` (blocks 50950500 to 50999999); the chunks tile the link's range end to end.
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749, https://doi.org/10.1090/S0025-5718-00-01290-4, Section 2 (the segmented sieve: every even n in a block is p + q with p a small prime and q a sieve survivor); contiguous block-range subgoal of the parent `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_s88`

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k4380 (b : Nat) (hb : b < 400000001)
    (hlo : 50994290 <= b) (hhi : b < 50994300) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
