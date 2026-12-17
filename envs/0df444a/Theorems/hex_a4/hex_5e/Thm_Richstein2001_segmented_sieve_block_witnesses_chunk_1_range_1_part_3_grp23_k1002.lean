-- Prove2me | Theorems.hex_a4.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1002
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1002
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-17T03:57:07.044552+00:00
-- url     : https://prove2.me/theorems/a45e012e-b034-5546-ae26-03c9e3e21a03
-- title:
--   Segmented sieve witnesses, blocks 52900340-52900359 (grp23 chunk 1002 of 2000)
-- statement:
--   For every block index $b$ with
--
--   $$
--   52900340\le b<52900360,
--   $$
--
--   every even integer $n$ with $\max(4,10^6 b)\le n\le\min(4\cdot10^{14},10^6(b+1)-1)$ can be written as $n=p+q$ with $p$ a prime, $2\le p\le 5569$, and $q$ a survivor of the sieve by the primes up to $2\cdot10^7$ on $[10^6 b-5569,\ \min(4\cdot10^{14},10^6(b+1)-1)]$ (`GoldbachSieve.survivors`).
--
--   Role: chunk 18 of 25 of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_s41`; the twenty consecutive block indices 52900340-52900359 are proved together in one file, as a single continuous coverage walk that is cut into twenty segments at the block boundaries, so the twenty blocks share one coverage invariant and one tail check.
--
--   Key steps: every prime `q` used by the walk is certified by Pocklington's criterion, packaged as a Pocklington record $(a, R, f_i^{e_i})$ with the order condition $a^{F/f}\not\equiv 1 \pmod q$; the frame `RSFrame` re-derives primality of $q$ from the record alone, so no external primality table is trusted. The walk maintains an invariant: every even integer below the current position is already a sum $p + q$ with $p$ a prime $\le 5569$, and the bitmask $M$ records which of the next even positions are covered. A step of length $d$ moves the position to $q + 3$ with $q = \mathrm{pos} + d - 3$, requires the even positions in the step to be covered already, and then adds the translate $q + p$ for every prime $p \le 5569$, i.e. the fixed mask `SPM3`. The submitted file packs the certified steps into machine words and replays the whole walk with `decide +kernel`; the final `finOK` check closes the remaining tail, so that `block_of_cov` turns the coverage into the stated conclusion.
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749, https://doi.org/10.1090/S0025-5718-00-01290-4, Section 2 (the segmented sieve: every even n in a block is p + q with p a small prime and q a sieve survivor); contiguous block-range subgoal of the parent `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_s41`

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_k1002
    (b : Nat) (hb : b < 400000001)
    (hlo : 52900340 <= b) (hhi : b < 52900360) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by sorry
end Richstein2001
