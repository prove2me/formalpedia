-- Prove2me | Theorems.hex_4f.hex_e5.Thm_WeakTree3_StarSmallOpenings_after_chain_upper
-- name    : WeakTree3.StarSmallOpenings.after_chain_upper
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-11T16:30:03.65776+00:00
-- url     : https://prove2.me/theorems/4fe504c9-fee8-5266-bdfa-7b224e19683f
-- title:
--   Star-then-chain upper bound
-- statement:
--   For a bad sequence opened by a star then a 4-chain, 6 plus the tail length is at most 32774.
-- source:
--   https://arxiv.org/abs/2601.19658 ; Dstty/weak-tree3 Lean repository ; Zhiqiu Cao, Zhihu (2026-12-04)

import Std
import Definitions.hex_23.hex_7d.Def_WeakTree3_definitions
import Definitions.hex_86.hex_86.Def_WeakTree3_branches

namespace WeakTree3.StarSmallOpenings
theorem after_chain_upper (xs : List RootedTree)
    (hbad : (starTree :: chainTree 4 :: xs).Pairwise (fun s t => ¬ Embeds s t)) :
    6 + xs.length ≤ 32774 := by sorry
end WeakTree3.StarSmallOpenings
