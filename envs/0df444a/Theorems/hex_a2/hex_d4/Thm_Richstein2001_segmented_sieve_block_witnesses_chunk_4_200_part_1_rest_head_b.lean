-- Prove2me | Theorems.hex_a2.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_4_200_part_1_rest_head_b
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_4_200_part_1_rest_head_b
-- status  : Proved
-- author  : @ichxorya
-- created : 2026-12-11T04:26:10.834856+00:00
-- url     : https://prove2.me/theorems/a2d4ca5a-8055-57d9-8420-3631031a9a52
-- title:
--   Segmented sieve witnesses, blocks 200000024-200000036
-- statement:
--   For each block index $b$ with $200000024\le b<200000037$, every even integer $n$ with $b\cdot 10^6\le n\le (b+1)\cdot 10^6-1$ (and $4\le n\le 4\cdot10^{14}$) can be written as $n=p+q$, where $p$ is a prime with $p\le 5569$ and $q$ is a survivor of the sieve by the primes up to $2\cdot10^7$ on the interval $[b\cdot10^6-5569,\ \min(4\cdot10^{14},(b+1)\cdot10^6-1)]$. This is one of three pieces of the range $[200000010,200000050)$ of Richstein's finite Goldbach verification.
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749, https://doi.org/10.1090/S0025-5718-00-01290-4; finite segmented sieve witness computation, block subrange 200000024-200000036.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001

theorem segmented_sieve_block_witnesses_chunk_4_200_part_1_rest_head_b (b : Nat) (hb : b < 400000001)
    (hlo : 200000024 <= b) (hhi : b < 200000037) :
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
