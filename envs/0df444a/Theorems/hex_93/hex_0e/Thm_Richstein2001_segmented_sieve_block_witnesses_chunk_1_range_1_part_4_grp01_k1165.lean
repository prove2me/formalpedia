-- Prove2me | Theorems.hex_93.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1165
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1165
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-18T22:20:08.396532+00:00
-- url     : https://prove2.me/theorems/930ea6c0-ac41-5344-a13c-453380891d8a
-- title:
--   Segmented sieve witnesses, blocks 53023280-53023299 (grp01 chunk 1165 of 2000)
-- statement:
--   For every block index $b$ with
--
--   $$
--   53023280\le b<53023300,
--   $$
--
--   every even integer $n$ with $\max(4,10^6 b)\le n\le\min(4\cdot10^{14},10^6(b+1)-1)$ can be written as $n=p+q$ with $p$ a prime, $2\le p\le 5569$, and $q$ a survivor of the sieve by the primes up to $2\cdot10^7$ on $[10^6 b-5569,\ \min(4\cdot10^{14},10^6(b+1)-1)]$ (`GoldbachSieve.survivors`).
--
--   Role: chunk 15 of 25 of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_s47` (blocks 53023000 to 53023499), which is link 47 of 80 of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01` (blocks 53000000 to 53039999); the chunks tile the link's range end to end.
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749, https://doi.org/10.1090/S0025-5718-00-01290-4, Section 2 (the segmented sieve: every even n in a block is p + q with p a small prime and q a sieve survivor); contiguous block-range subgoal of the parent `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_s47`

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp01_k1165 (b : Nat) (hb : b < 400000001)
    (hlo : 53023280 <= b) (hhi : b < 53023300) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
