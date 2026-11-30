-- Prove2me | Theorems.hex_da.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_half
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_half
-- status  : Open
-- author  : @Eyal1990
-- created : 2026-09-25T22:05:53.128495+00:00
-- url     : https://prove2.me/theorems/dae77f74-50b4-4061-9866-18dd95ab87ef
-- title:
--   Chunk 3 part 1 lower_half
-- statement:
--   For each block index from 150,000,000 through 159,999,999, every even integer in the first 500,000 positions of the block has the required prime plus sieve-survivor representation.
-- source:
--   Subrange of Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1; Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_3_part_1_lower_half
    (b : Nat) (hb : b < 400000001) (hlo : 150000000 ≤ b)
    (hhi : b < 160000000) :
    ∀ n ∈ ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)),
      n ≤ b * 1000000 + 499999 ->
      ∃ p ∈ ((Finset.Icc 2 5569).filter Nat.Prime),
        ∃ q ∈ GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000,
          n = p + q := by sorry
end Richstein2001
