-- Prove2me | Theorems.hex_c6.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0021
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0021
-- status  : Proved
-- author  : @Ethan Cheung Wang
-- created : 2026-10-21T07:32:35.155348+00:00
-- url     : https://prove2.me/theorems/c6555507-a475-40ec-9927-c286477e257e
-- title:
--   blocks 50010200-50010209 (grp01 micro-chunk 21)
-- statement:
--   Million-blocks $50010200$–$50010209$.
-- source:
--   J. Richstein, Math. Comp. 70 (2001); micro-chunk of upper_grp01.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0021 (b : Nat) (hb : b < 400000001)
    (hlo : 50010200 <= b) (hhi : b < 50010210) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
