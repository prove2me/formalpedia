-- Prove2me | Theorems.hex_6c.hex_a0.Thm_RRV16_stopped_canonical_moment
-- name    : RRV16.stopped_canonical_moment
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-08T18:41:11.709881+00:00
-- url     : https://prove2.me/theorems/6ca0d48a-d990-5b61-9ada-fd0b3cf8c4ed
-- title:
--   Canonical exponential moment for stopped privacy loss
-- statement:
--   For a discrete adaptive pure-DP game, stop before the first round rejected by any history-dependent cost test, or at a fixed finite horizon. Let $A$ be the signed transcript privacy loss minus its predictable conditional drift and $V$ the sum of the accepted squared privacy parameters. For every real $u$, under either world, $$\mathbb E[\exp(uA-u^2 V/2)]\le1.$$ This is the terminal canonical moment estimate for the compensated loss martingale, including the visible random seed.
-- source:
--   Rogers, Roth, Ullman and Vadhan, arXiv:1605.08294v3, §4, Equations (2), (4), (5), Theorem 4.3 and the martingale construction in the proof of Theorem 5.1. https://arxiv.org/pdf/1605.08294

import Definitions.hex_8f.hex_a2.Def_RRV16_StoppedLoss
import Definitions.hex_58.hex_5f.Def_RRV16_Bounds

namespace RRV16

theorem stopped_canonical_moment {S Y : Type} (seed : PMF S) (G : S → PureGame Y)
    (allow : List ℝ → Prop) (b : Bool) (k : ℕ) (u : ℝ) :
    let p := view seed G allow b k
    let q := view seed G allow (!b) k
    (∑' v : S × List Y, p v * ENNReal.ofReal (Real.exp
      (u * centeredLoss p q G b v - u ^ 2 / 2 * energy (schedule (G v.1) v.2)))) ≤ 1 := by sorry

end RRV16
