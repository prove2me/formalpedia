-- Prove2me | Theorems.hex_86.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1104b
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1104b
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-17T16:32:45.481675+00:00
-- url     : https://prove2.me/theorems/86ba1e2d-cbb8-5ec1-9f71-406c24153a8d
-- title:
--   Segmented sieve witnesses, blocks 52662060-52662079 (grp17 chunk 1104 of 2000)
-- statement:
--   For every block index $b$ with
--
--   $$
--   52662060\le b<52662080,
--   $$
--
--   every even integer $n$ with $\max(4,10^6 b)\le n\le \min(4\cdot10^{14},10^6(b+1)-1)$ can be written as $n=p+q$ with $p$ a prime, $2\le p\le 5569$, and $q$ a survivor of the sieve by the primes up to $2\cdot10^7$ on $[10^6 b-5569,\ \min(4\cdot10^{14},10^6(b+1)-1)]$ (\x60GoldbachSieve.survivors\x60).
--
--   Role: one of the 25 contiguous 20-block chunks of \x60Richstein2001.grp17_s45\x60 (blocks 52662000-52662060); the twenty consecutive block indices 52662060-52662079 are proved together in one file, as twenty self-contained coverage walks, one per block, each cut at the block boundary.
--
--   Key steps: every prime \x60q\x60 used by the walk is certified by Pocklington's criterion, packaged as a Pocklington record $(a, R, f_i^{e_i})$ with the order condition $a^{F/f}\not\equiv 1 \pmod q$; the frame \x60RSFrame\x60 re-derives primality of \x60q\x60 from the record alone, so no external primality table is trusted. The walk maintains an invariant: every even integer below the current position is already a sum $p + q$ with $p$ a prime $\le 5569$, and the bitmask $M$ records which of the next even positions are covered. A step of length $d$ moves the position to $q + 3$ with $q = \mathrm{pos} + d - 3$, requires the even positions in the step to be covered already, and then adds the translate $q + p$ for every prime $p \le 5569$, i.e. the fixed mask \x60SPM3\x60.
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749, Section 2; contiguous block-range subgoal of parent grp17_s45

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1104b (b : Nat) (hb : b < 400000001)
    (hlo : 52662060 <= b) (hhi : b < 52662080) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
