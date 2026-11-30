-- Prove2me | Theorems.hex_99.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0014
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0014
-- status  : Proved
-- author  : @Ethan Cheung Wang
-- created : 2026-10-21T07:02:26.342087+00:00
-- url     : https://prove2.me/theorems/99e96805-a297-4e14-98dc-d582d10f8fac
-- title:
--   blocks 50010130-50010139 (grp01 micro-chunk 14)
-- statement:
--   Million-blocks $50010130$–$50010139$.
-- source:
--   J. Richstein, Math. Comp. 70 (2001); micro-chunk of upper_grp01.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0014 (b : Nat) (hb : b < 400000001)
    (hlo : 50010130 <= b) (hhi : b < 50010140) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
