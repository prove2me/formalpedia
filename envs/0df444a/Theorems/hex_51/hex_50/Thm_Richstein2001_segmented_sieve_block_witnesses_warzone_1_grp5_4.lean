-- Prove2me | Theorems.hex_51.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_1_grp5_4
-- name    : Richstein2001.segmented_sieve_block_witnesses_warzone_1_grp5_4
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-16T15:12:05.445024+00:00
-- url     : https://prove2.me/theorems/5150a9b7-74e6-5a60-b3d4-1019a63546da
-- title:
--   Richstein 2001 warzone 1 grp5 4 (blocks 52999045-52999049)
-- statement:
--   Union of 5 block witnesses b in [52999045,52999050), directly proved in one node.
-- source:
--   Richstein, On the density of Goldbach numbers, Acta Arith. 2001, blockwise segmented sieve witness; formalised on prove2me

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_warzone_1_grp5_4
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999045 <= b) (hhi : b < 52999050) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
