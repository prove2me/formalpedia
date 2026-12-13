-- Prove2me | Theorems.hex_a4.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2732
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2732
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-13T03:30:24.639837+00:00
-- url     : https://prove2.me/theorems/a43cbc48-46b4-521c-b75f-c5558745e22a
-- title:
--   Segmented sieve witnesses, blocks 51947310-51947319 (grp24 chunk 2732 of 4000)
-- statement:
--   For every block index $b$ with
--
--   $$
--   51947310\le b<51947320,
--   $$
--
--   every even integer $n$ with $\max(4,10^6 b)\le n\le\min(4\cdot10^{14},10^6(b+1)-1)$ can be written as $n=p+q$ with $p$ a prime, $2\le p\le 5569$, and $q$ a survivor of the sieve by the primes up to $2\cdot10^7$ on $[10^6 b-5569,\ \min(4\cdot10^{14},10^6(b+1)-1)]$ (`GoldbachSieve.survivors`).
--
--   Role: chunk 32 of 50 of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s55` (blocks 51947000 to 51947499), which is link 55 of 80 of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24` (blocks 51920000 to 51959999); the chunks tile the link's range end to end.
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749, https://doi.org/10.1090/S0025-5718-00-01290-4, Section 2 (the segmented sieve: every even n in a block is p + q with p a small prime and q a sieve survivor); contiguous block-range subgoal of the parent `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s55`

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k2732 (b : Nat) (hb : b < 400000001)
    (hlo : 51947310 <= b) (hhi : b < 51947320) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
