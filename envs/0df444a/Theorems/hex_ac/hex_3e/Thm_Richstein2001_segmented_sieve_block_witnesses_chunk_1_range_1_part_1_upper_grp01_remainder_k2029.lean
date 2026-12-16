-- Prove2me | Theorems.hex_ac.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k2029
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k2029
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-16T05:46:59.473118+00:00
-- url     : https://prove2.me/theorems/ac3e5d5a-543a-5e70-aaa3-e40b641eaeb1
-- title:
--   Segmented sieve witnesses, blocks 50050780-50050799 (grp01 chunk 2029 of 2464)
-- statement:
--   For every block index $b$ with
--
--   $$
--   50050780\le b<50050800,
--   $$
--
--   every even integer $n$ with $\max(4,10^6 b)\le n\le\min(4\cdot10^{14},10^6(b+1)-1)$ can be written as $n=p+q$ with $p$ a prime, $2\le p\le 5569$, and $q$ a survivor of the sieve by the primes up to $2\cdot10^7$ on $[10^6 b-5569,\ \min(4\cdot10^{14},10^6(b+1)-1)]$ (`GoldbachSieve.survivors`).
--
--   Role: chunk 13 of 32 of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_s64` (blocks 50050540 to 50051179), which is link 64 of 77 of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder` (blocks 50010220 to 50059499); the chunks tile the link's range end to end.
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749, https://doi.org/10.1090/S0025-5718-00-01290-4, Section 2 (the segmented sieve: every even n in a block is p + q with p a small prime and q a sieve survivor); contiguous block-range subgoal of the parent `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_s64`

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k2029 (b : Nat) (hb : b < 400000001)
    (hlo : 50050780 <= b) (hhi : b < 50050800) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
