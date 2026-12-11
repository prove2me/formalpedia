-- Prove2me | Theorems.hex_97.hex_71.Thm_WeakTree3_CaterpillarOpening_caterpillar_opening_upper
-- name    : WeakTree3.CaterpillarOpening.caterpillar_opening_upper
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-11T16:30:03.820621+00:00
-- url     : https://prove2.me/theorems/977123d1-df2e-500b-a876-e42e839147c0
-- title:
--   Caterpillar-opening upper bound
-- statement:
--   For a bad sequence that avoids the star and the fork 0 1 1 at every tail element and satisfies the row budget, 6 plus the tail length is at most 2^40.
-- source:
--   https://arxiv.org/abs/2601.19658 ; Dstty/weak-tree3 Lean repository ; Zhiqiu Cao, Zhihu (2026-12-04)

import Std
import Definitions.hex_23.hex_7d.Def_WeakTree3_definitions
import Definitions.hex_86.hex_86.Def_WeakTree3_branches

namespace WeakTree3.CaterpillarOpening
theorem caterpillar_opening_upper (xs : List RootedTree)
    (sAvoid : ∀ t ∈ xs, ¬ Embeds starTree t)
    (fAvoid : ∀ t ∈ xs, ¬ Embeds (forkTree 0 1 1) t)
    (bad : xs.Pairwise fun x y => ¬ Embeds x y)
    (fits : RowCharging.Fits (fun t => t.vertices.length) 6 xs) :
    6 + xs.length ≤ 1099511627776 := by sorry
end WeakTree3.CaterpillarOpening
