-- Prove2me | Theorems.hex_50.hex_73.Thm_WeakTree3_PartitionOpening_spider_length_le
-- name    : WeakTree3.PartitionOpening.spider_length_le
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-11T16:30:02.757581+00:00
-- url     : https://prove2.me/theorems/50733662-ce5d-543c-9bc9-eead3f98cfd0
-- title:
--   Spider-opening budget bound
-- statement:
--   For a bad sequence beginning with the spider tree (forkTree 1 0 0) under the row budget, the total length is at most 10^14.
-- source:
--   https://arxiv.org/abs/2601.19658 ; Dstty/weak-tree3 Lean repository ; Zhiqiu Cao, Zhihu (2026-12-04)

import Std
import Definitions.hex_23.hex_7d.Def_WeakTree3_definitions
import Definitions.hex_86.hex_86.Def_WeakTree3_branches

namespace WeakTree3.PartitionOpening
theorem spider_length_le (ts : List RootedTree)
    (fit : RowCharging.Fits (fun t : RootedTree => t.vertices.length) 5 ts)
    (bad : (forkTree 1 0 0 :: ts).Pairwise (fun p q => ¬ Embeds p q)) :
    (forkTree 1 0 0 :: ts).length ≤ 100000000000000 := by sorry
end WeakTree3.PartitionOpening
