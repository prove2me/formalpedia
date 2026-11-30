-- Prove2me | Theorems.hex_73.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_6_part_5_sub_345
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_6_part_5_sub_345
-- status  : Open
-- author  : @Eyal1990
-- created : 2026-09-25T21:57:37.574015+00:00
-- url     : https://prove2.me/theorems/73b0442a-5ce8-444e-84a2-a43c91069272
-- title:
--   Segmented sieve witnesses, block range 345000000-345999999
-- statement:
--   For each block index b in [345000000,346000000), every even integer in the corresponding interval has a representation n = p + q, where p is a prime at most 5569 and q survives sieving by primes through 20,000,000 in the prescribed interval. This is a one-million-block subrange of Richstein's finite Goldbach verification.
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4 � 10^14, Math. Comp. 70 (2001), 1745-1749, DOI: 10.1090/S0025-5718-00-01290-4; computational block-range subgoal.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_6_part_5_sub_345 (b : Nat) (hb : b < 400000001)
    (hlo : LE.le 345000000 b) (hhi : b < 346000000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
