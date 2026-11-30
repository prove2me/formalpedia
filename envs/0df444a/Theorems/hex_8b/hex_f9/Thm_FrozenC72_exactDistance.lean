-- Prove2me | Theorems.hex_8b.hex_f9.Thm_FrozenC72_exactDistance
-- name    : FrozenC72.exactDistance
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T11:09:37.534943+00:00
-- url     : https://prove2.me/theorems/8bf9c43f-9246-5364-ab00-e89122d61375
-- title:
--   Exact full-stage distance for the frozen C72 instance
-- statement:
--   For n=6 and eta=1/100, begin with the undirected triangle on labels 1,2,3 and insert 4,5,6 in order: at each stage choose an edge currently present, delete it, and add the two edges from its endpoints to the new vertex. The domain is exactly these genuine three-step histories. In coordinate order, the 19 stage-edge coordinates are stage 4: 12,13,23; stage 5: 12,13,14,23,24,34; stage 6: 12,13,14,15,23,24,25,34,35,45. The base target is 1/2 at stage-4 edges 12,23; stage-5 edges 12,13; stage-6 edges 13,34; and zero elsewhere. The block center is 1/3, 1/6, 1/10 at stages 4,5,6, and X_eta=(99/100)base_X+(1/100)c_6. Thus X_eta in the 19-coordinate order is (299/600,1/300,299/600; 149/300,149/300,1/600,1/600,1/600,1/600; 1/1000,62/125,1/1000,1/1000,1/1000,1/1000,1/1000,62/125,1/1000,1/1000). Over nonnegative real laws on the genuine histories with total mass one, the minimum unweighted full-stage squared Euclidean distance is exactly 4944133/69200000. This is only the frozen finite optimization, not a P≠NP claim or a reduced-coordinate distance statement.
-- source:
--   Frozen C72 exact projection, PROOF.md; source commit 0f99ff2d152809bffabf2e6ee787db73f78a15b7

import Definitions.hex_8e.hex_ba.Def_T69FrozenC72

theorem FrozenC72.exactDistance : FrozenC72.ExactDistanceClaim := by sorry
