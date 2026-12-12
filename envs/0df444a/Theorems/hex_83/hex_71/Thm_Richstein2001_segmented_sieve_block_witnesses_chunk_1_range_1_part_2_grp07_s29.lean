-- Prove2me | Theorems.hex_83.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s29
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s29
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-10T21:28:33.814196+00:00
-- url     : https://prove2.me/theorems/83713ce4-8144-52a1-84d6-3fd8b34525ea
-- title:
--   Segmented sieve witnesses, blocks 51254000-51254499 (grp07 link 29 of 80)
-- statement:
--   For every block index $b$ with
--
--   $$
--   51254000\le b<51254500,
--   $$
--
--   every even integer $n$ with $\max(4,10^6 b)\le n\le\min(4\cdot10^{14},10^6(b+1)-1)$ can be written as $n=p+q$ with $p$ a prime, $2\le p\le 5569$, and $q$ a survivor of the sieve by the primes up to $2\cdot10^7$ on $[10^6 b-5569,\ \min(4\cdot10^{14},10^6(b+1)-1)]$ (`GoldbachSieve.survivors`).
--
--   Role: link 29 of 80 of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07` (blocks 51240000 to 51279999); the links tile that range end to end. It is itself split into 50 contiguous chunks of 10 blocks (`Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_kKKKK`, K = 1401..1450).
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749, https://doi.org/10.1090/S0025-5718-00-01290-4, Section 2 (the segmented sieve: every even n in a block is p + q with p a small prime and q a sieve survivor); contiguous block-range subgoal of the parent `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07`

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s29 (b : Nat) (hb : b < 400000001)
    (hlo : 51254000 <= b) (hhi : b < 51254500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
