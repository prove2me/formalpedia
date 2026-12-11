-- Prove2me | Theorems.hex_5d.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_4_200_part_1_head
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_4_200_part_1_head
-- status  : Proved
-- author  : @ichxorya
-- created : 2026-12-11T01:26:53.653057+00:00
-- url     : https://prove2.me/theorems/5d84f778-c6a6-5a3f-97a2-4f15d036a279
-- title:
--   Segmented sieve witnesses, blocks 200000000-200000009
-- statement:
--   For each block index $b$ with $200000000\le b<200000010$, every even integer $n$ with $b\cdot 10^6\le n\le (b+1)\cdot 10^6-1$ (and $4\le n\le 4\cdot10^{14}$) can be written as $n=p+q$, where $p$ is a prime with $p\le 5569$ and $q$ is a survivor of the sieve by the primes up to $2\cdot10^7$ on the interval $[b\cdot10^6-5569,\ \min(4\cdot10^{14},(b+1)\cdot10^6-1)]$. This is the first ten blocks of the open range $[200000000,202000000)$ of Richstein's finite Goldbach verification.
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749, https://doi.org/10.1090/S0025-5718-00-01290-4; finite segmented sieve witness computation, block subrange 200000000-200000009.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001

theorem segmented_sieve_block_witnesses_chunk_4_200_part_1_head (b : Nat) (hb : b < 400000001)
    (hlo : 200000000 <= b) (hhi : b < 200000010) :
    forall n : Nat,
      Membership.mem ((Finset.Icc (max 4 (b * 1000000))
        (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      (Exists fun p : Nat => And
        (Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p)
        (Exists fun q : Nat => And
          (Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
            (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q)
          (n = p + q))) := by sorry

end Richstein2001
