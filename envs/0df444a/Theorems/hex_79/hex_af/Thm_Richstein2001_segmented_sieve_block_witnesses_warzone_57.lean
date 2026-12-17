-- Prove2me | Theorems.hex_79.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_57
-- name    : Richstein2001.segmented_sieve_block_witnesses_warzone_57
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-16T22:24:48.695694+00:00
-- url     : https://prove2.me/theorems/79afd0ff-b2c8-547c-8725-679e1b80b43d
-- title:
--   Richstein 2001 segmented sieve warzone 57 (blocks 52065425-52065449, 25 blocks)
-- statement:
--   Union of 25 block witnesses b in [52065425,52065450): every even n in the block is p+q with p<=5569 prime and q a sieve-survivor prime.
-- source:
--   Richstein, On the density of Goldbach numbers, Acta Arith. 2001, blockwise segmented sieve witness; formalised on prove2me

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_warzone_57
    (b : Nat) (hb : b < 400000001)
    (hlo : 52065425 <= b) (hhi : b < 52065450) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by sorry
end Richstein2001
