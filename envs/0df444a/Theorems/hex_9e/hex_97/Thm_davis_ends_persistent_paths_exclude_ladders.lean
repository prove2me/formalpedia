-- Prove2me | Theorems.hex_9e.hex_97.Thm_davis_ends_persistent_paths_exclude_ladders
-- name    : davis_ends_persistent_paths_exclude_ladders
-- status  : Proved
-- author  : @ashivkum
-- created : 2026-12-11T21:10:25.015412+00:00
-- url     : https://prove2.me/theorems/9e97a648-b462-5205-8f5c-c1f90cc76a04
-- title:
--   Persistent paths obstruct a cofinal ladder between inverse systems of groups
-- statement:
--   Let $A$ and $B$ be inverse sequences of groups and let $G$ be a group. Suppose $A$ contains persistent paths of $G$-images: paths of every finite length can be realized at arbitrarily later stages, adjacent images commute, their composite to a product of $G$-coordinates is surjective, each vertex survives at the detecting stage, and the first survives at a fixed early stage. Suppose $B$ has labeled factor actions as in the definition: each nontrivial image of $G$ fixes a unique vertex, its stabilizer is covered by the indicated factor, and truncation kills factors labeled after the truncation index. If each factor $H_i$ has a bound on the integers $k$ for which $H_i$ surjects onto $G^k$, then
--
--   $$\operatorname{Ladder}(A,B)=\varnothing.$$
--
--   Here a ladder consists of homomorphisms interleaving cofinal subsequences and reproducing both bonding maps on adjacent composites. In the manuscript this is the algebraic obstruction used to distinguish the proposed end tower from free-product deletion towers.
-- source:
--   Universal covers beyond the classical Davis end tower, section 3, The obstruction in the pro-category, and companion DavisEnds/Tower.lean, theorem no_ladder.

import Definitions.hex_10.hex_eb.Def_davis_ends_tower_data

open DavisEnds.Tower

theorem davis_ends_persistent_paths_exclude_ladders (A B : System) (G : GroupObj) (paths : PersistentPaths A G)
    (data : FactorData B G) (cap : Nat → Nat) (bound : CapacityBound G data.factor cap) :
    ¬ Nonempty (Ladder A B) := by sorry
