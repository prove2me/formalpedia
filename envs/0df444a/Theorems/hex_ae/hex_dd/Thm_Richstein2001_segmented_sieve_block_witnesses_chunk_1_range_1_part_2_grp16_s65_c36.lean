-- Prove2me | Theorems.hex_ae.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c36
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c36
-- status  : Proved
-- author  : @もち
-- created : 2026-12-14T23:56:17.445364+00:00
-- url     : https://prove2.me/theorems/aedd74d8-077a-5f30-99e1-7d92f141e1ad
-- title:
--   Richstein segmented sieve witnesses for blocks 51,632,350–51,632,359
-- statement:
--   For each block index $b$ satisfying
--
--   $$
--   51,632,350 \le b < 51,632,360,
--   $$
--
--   every even integer $n$ with $\max(4, 10^6 b) \le n \le \min(4 \cdot 10^{14}, 10^6(b+1)-1)$ can be written as $n = p + q$, where $p$ is a prime satisfying $2 \le p \le 5569$ and $q$ is a survivor of the sieve by all primes up to $2 \cdot 10^7$ on $[10^6 b - 5569, \min(4 \cdot 10^{14}, 10^6(b+1)-1)]$.
--
--   This is contiguous 10-block chunk 36 of 50 decomposing `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65`.
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749, https://doi.org/10.1090/S0025-5718-00-01290-4, Section 2; contiguous 10-block subgoal 36/50 of https://prove2.me/theorems/699ecee6-01b7-51f0-a1d8-484d043f3591

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s65_c36 (b : Nat) (hb : b < 400000001)
    (hlo : 51632350 <= b) (hhi : b < 51632360) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
