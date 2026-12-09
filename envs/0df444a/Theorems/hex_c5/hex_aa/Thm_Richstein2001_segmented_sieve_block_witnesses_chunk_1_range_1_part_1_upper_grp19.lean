-- Prove2me | Theorems.hex_c5.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19
-- status  : Proved
-- author  : @Ethan Cheung Wang
-- created : 2026-10-21T05:36:22.523753+00:00
-- url     : https://prove2.me/theorems/c5aad753-9e7a-4558-9ff4-c706548db9db
-- title:
--   Segmented sieve witnesses, blocks 50901000-50950499 (group 19 of 20 of part_1_upper)
-- statement:
--   For every block index $b$ with
--
--   $$
--   50901000\le b<50950500,
--   $$
--
--   every even integer $n$ with $\max(4,10^6 b)\le n\le\min(4\cdot10^{14},10^6(b+1)-1)$ can be written as $n=p+q$ with $p$ a prime, $2\le p\le 5569$, and $q$ a survivor of the sieve by the primes up to $2\cdot10^7$ on $[10^6 b-5569,\ \min(4\cdot10^{14},10^6(b+1)-1)]$ (`GoldbachSieve.survivors`).
--
--   Role: group $19$ of $20$ of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper` (blocks $50010000$ to $50999999$); the groups tile that range end to end. Each group has width $49500$ in the block index $b$.
--
--   **Formalization Note** The conclusion matches the parent `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper` exactly; only the range of $b$ is restricted. This mirrors the already-proved decomposition of the sibling `..._part_1_lower` into twenty groups.
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749, https://doi.org/10.1090/S0025-5718-00-01290-4, Section 2 (the segmented sieve: every even n in a block is p + q with p a small prime and q a sieve survivor); contiguous block-range subgoal of the parent `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper`.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19 (b : Nat) (hb : b < 400000001)
    (hlo : 50901000 <= b) (hhi : b < 50950500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
