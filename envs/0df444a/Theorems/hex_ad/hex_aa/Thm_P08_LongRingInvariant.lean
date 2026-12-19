-- Prove2me | Theorems.hex_ad.hex_aa.Thm_P08_LongRingInvariant
-- name    : P08_LongRingInvariant
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T21:37:41.367531+00:00
-- url     : https://prove2.me/theorems/adaacb71-de2b-539e-ac4a-202b57d10687
-- title:
--   A low occupied position obstructs distant guarded targets in a long-ring transition system
-- statement:
--   For natural numbers n, r, t with n ≥ 3r+2t+1, each legal step preserves the following invariant: all occupied positions are at most 2r+t, and every nonempty state has an occupied position at most r. Every state reachable from the empty state satisfies this invariant. Consequently, for any D > 2r, no reachable state has D occupied and every other occupied position near D under the specified near relation.
-- source:
--   Historical P13 workbench B/P08-long-ring-invariant-20261208T160800Z/Proof.lean, LongRing.preserve, reachable and cannotGround (SHA-256 65bd563586204856685250366798efd13f3a450a4ce5fb2c786bc82ab2132b4a). Scope from README.md.

import Definitions.hex_14.hex_f8.Def_P08_LongRingInvariantModel

theorem P08_LongRingInvariant : LongRing.Statement := by sorry
