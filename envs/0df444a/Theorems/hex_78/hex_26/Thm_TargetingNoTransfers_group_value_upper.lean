-- Prove2me | Theorems.hex_78.hex_26.Thm_TargetingNoTransfers_group_value_upper
-- name    : TargetingNoTransfers.group_value_upper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:00:06.160489+00:00
-- url     : https://prove2.me/theorems/7826d2dc-10fa-5a5a-a2b7-7dbff99e5409
-- title:
--   A supply bound for the value of a group
-- statement:
--   Under the standing assumptions of the observable-group model, fix a group $r$ and any nonnegative supply vector $s$. Its group-size-adjusted welfare satisfies
--   $$W_r(s)\le\sum_i v_{ri}s_i,$$
--   where $v_{ri}$ is the supremum of the group's weighted value for good $i$. This bounds the welfare forgone when a group is excluded.
-- source:
--   F. Tokarski, Targeting Without Transfers, https://arxiv.org/pdf/2602.00487v7, Appendix E.1, p. 63, (43)

import Definitions.hex_93.hex_7a.Def_TargetingNoTransfers_Groups
open MeasureTheory TargetingNoTransfers

theorem TargetingNoTransfers.group_value_upper {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing)
    (r : Fin R) (s : Pt N) (hs : ∀ i, 0 ≤ s i) :
    groupValue GP r s ≤ ∑ i, vGroup GP r i * s i := by sorry
