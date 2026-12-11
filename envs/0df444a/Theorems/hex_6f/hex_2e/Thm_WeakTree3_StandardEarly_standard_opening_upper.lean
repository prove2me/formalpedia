-- Prove2me | Theorems.hex_6f.hex_2e.Thm_WeakTree3_StandardEarly_standard_opening_upper
-- name    : WeakTree3.StandardEarly.standard_opening_upper
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-11T16:30:03.724311+00:00
-- url     : https://prove2.me/theorems/6f2ec3b4-25b9-5bfe-a452-5f60f6413689
-- title:
--   Standard-opening upper bound
-- statement:
--   For a bad sequence opened by a star then a comb, with per-index vertex budget, 2 plus the tail length is at most 3*2^48-8.
-- source:
--   https://arxiv.org/abs/2601.19658 ; Dstty/weak-tree3 Lean repository ; Zhiqiu Cao, Zhihu (2026-12-04)

import Std
import Definitions.hex_23.hex_7d.Def_WeakTree3_definitions
import Definitions.hex_86.hex_86.Def_WeakTree3_branches

namespace WeakTree3.StandardEarly
theorem standard_opening_upper (xs : List RootedTree)
    (fit : ∀ i : Fin xs.length, (xs.get i).vertices.length ≤ 6+i.val)
    (bad : (starTree :: combTree :: xs).Pairwise fun p q => ¬ WeakTree3.Embeds p q) :
    2+xs.length ≤ 3*2^48-8 := by sorry
end WeakTree3.StandardEarly
