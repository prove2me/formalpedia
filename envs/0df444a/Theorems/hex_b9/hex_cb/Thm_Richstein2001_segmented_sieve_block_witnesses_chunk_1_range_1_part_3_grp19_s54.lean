-- Prove2me | Theorems.hex_b9.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s54
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s54
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-16T03:27:09.875939+00:00
-- url     : https://prove2.me/theorems/b9cbe5b1-7971-517d-9ec0-4395cd86729d
-- title:
--   Segmented sieve witnesses, blocks 52746500-52746999 (grp19 link 54 of 80)
-- statement:
--   For every block index $b$ with
--
--   $$
--   52746500\le b<52747000,
--   $$
--
--   every even integer $n$ with $\max(4,10^6 b)\le n\le\min(4\cdot10^{14},10^6(b+1)-1)$ can be written as $n=p+q$ with $p$ a prime, $2\le p\le 5569$, and $q$ a survivor of the sieve by the primes up to $2\cdot10^7$ on $[10^6 b-5569,\ \min(4\cdot10^{14},10^6(b+1)-1)]$ (`GoldbachSieve.survivors`).
--
--   Role: link 54 of 80 of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19` (blocks 52720000 to 52759999); the links tile that range end to end. It is itself split into 25 contiguous chunks of 20 blocks (`Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_kKKKK`, K = 1326..1350).
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749, https://doi.org/10.1090/S0025-5718-00-01290-4, Section 2 (the segmented sieve: every even n in a block is p + q with p a small prime and q a sieve survivor); contiguous block-range subgoal of the parent `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19`

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp19_s54 (b : Nat) (hb : b < 400000001)
    (hlo : 52746500 <= b) (hhi : b < 52747000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
