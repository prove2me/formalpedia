-- Prove2me | Theorems.hex_6e.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0026
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0026
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-19T06:48:51.392483+00:00
-- url     : https://prove2.me/theorems/6e71c94b-322b-5030-a809-d8130f3906b0
-- title:
--   Segmented sieve witnesses, blocks 53200500-53200519 (grp06 chunk 26 of 2000)
-- statement:
--   For every block index $b$ with
--
--   $$
--   53200500\le b<53200520,
--   $$
--
--   every even integer $n$ with $\max(4,10^6 b)\le n\le\min(4\cdot10^{14},10^6(b+1)-1)$ can be written as $n=p+q$ with $p$ a prime, $2\le p\le 5569$, and $q$ a survivor of the sieve by the primes up to $2\cdot10^7$ on $[10^6 b-5569,\ \min(4\cdot10^{14},10^6(b+1)-1)]$ (`GoldbachSieve.survivors`).
--
--   Role: chunk 1 of 25 of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_s02` (blocks 53200500 to 53200999), which is link 2 of 80 of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06` (blocks 53200000 to 53239999); the chunks tile the link's range end to end.
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749, https://doi.org/10.1090/S0025-5718-00-01290-4, Section 2 (the segmented sieve: every even n in a block is p + q with p a small prime and q a sieve survivor); contiguous block-range subgoal of the parent `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_s02`

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k0026 (b : Nat) (hb : b < 400000001)
    (hlo : 53200500 <= b) (hhi : b < 53200520) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
