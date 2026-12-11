-- Prove2me | Theorems.hex_bd.hex_94.Thm_WeakTree3_after_depthOne_upper
-- name    : WeakTree3.after_depthOne_upper
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-11T16:30:03.70943+00:00
-- url     : https://prove2.me/theorems/bd943a36-2e20-506d-aa44-c799228ea669
-- title:
--   Star-then-depth-one upper bound
-- statement:
--   For a bad sequence opened by a star then forkTree 2 0 0 under the row budget, 6 plus the tail length is at most 844424930131964.
-- source:
--   https://arxiv.org/abs/2601.19658 ; Dstty/weak-tree3 Lean repository ; Zhiqiu Cao, Zhihu (2026-12-04)

import Std
import Definitions.hex_23.hex_7d.Def_WeakTree3_definitions
import Definitions.hex_86.hex_86.Def_WeakTree3_branches

namespace WeakTree3
theorem after_depthOne_upper (xs : List RootedTree)
    (bad : (starTree :: forkTree 2 0 0 :: xs).Pairwise (fun a b => ¬ Embeds a b))
    (fit : RowCharging.Fits (fun t => t.vertices.length) 6 xs) :
    6+xs.length ≤ 844424930131964 := by sorry
end WeakTree3
