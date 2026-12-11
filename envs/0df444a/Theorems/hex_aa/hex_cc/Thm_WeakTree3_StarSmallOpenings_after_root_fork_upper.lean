-- Prove2me | Theorems.hex_aa.hex_cc.Thm_WeakTree3_StarSmallOpenings_after_root_fork_upper
-- name    : WeakTree3.StarSmallOpenings.after_root_fork_upper
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-11T16:30:04.084968+00:00
-- url     : https://prove2.me/theorems/aacc89ef-e00d-54af-992c-6671a6667ccf
-- title:
--   Star-then-root-fork upper bound
-- statement:
--   For a bad sequence opened by a star then forkTree 0 2 0 under the row budget, 6 plus the tail length is at most 786432.
-- source:
--   https://arxiv.org/abs/2601.19658 ; Dstty/weak-tree3 Lean repository ; Zhiqiu Cao, Zhihu (2026-12-04)

import Std
import Definitions.hex_23.hex_7d.Def_WeakTree3_definitions
import Definitions.hex_86.hex_86.Def_WeakTree3_branches

namespace WeakTree3.StarSmallOpenings
theorem after_root_fork_upper (xs : List RootedTree)
    (hbad : (starTree :: forkTree 0 2 0 :: xs).Pairwise (fun s t => ¬ Embeds s t))
    (hfit : RowCharging.Fits (fun t : RootedTree => t.vertices.length) 6 xs) :
    6 + xs.length ≤ 786432 := by sorry
end WeakTree3.StarSmallOpenings
