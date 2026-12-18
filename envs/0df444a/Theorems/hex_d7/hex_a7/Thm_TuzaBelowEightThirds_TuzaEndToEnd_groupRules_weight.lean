-- Prove2me | Theorems.hex_d7.hex_a7.Thm_TuzaBelowEightThirds_TuzaEndToEnd_groupRules_weight
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.groupRules_weight
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:55:06.39649+00:00
-- url     : https://prove2.me/theorems/d7a714f0-aa2d-52d1-a1a5-ca9115426628
-- title:
--   Per-Group Check-Rule Weight Bounds for Size-3 and Size-2/4+ Greedy Groups
-- statement:
--   Let $g$ be the $i$-th greedy page group of size $\delta = |g.\mathrm{sources}| \ge 1$ in a lexicographically optimal three-packing $(O, A, P)$ of $G = (V, E)$, and let $\mathrm{count}(r)$ denote the number of vertex two-colorings $c : V \to \{0, 1\}$ on which rule $r$ fires. The check-triangle rule list $\mathcal{R}_g = \mathrm{groupRules}(i)$ satisfies
--
--   $$
--   8 \sum_{r \in \mathcal{R}_g} \mathrm{count}(r) + \Delta(\delta)\,2^{|V|} \le B(\delta)\,2^{|V|},
--   $$
--
--   where $(\Delta(1), B(1)) = (0, 0)$, $(\Delta(3), B(3)) = (12, 24)$, and $(\Delta(\delta), B(\delta)) = (10, 8\delta)$ for $\delta = 2$ or $\delta \ge 4$. This establishes the sharpened saving of $12$ per size-$3$ group versus $10$ per group of size $2$ or at least $4$ in Proposition 3.5.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 3.2, Proposition 3.5 (TuzaSection34.lean)

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Std
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1
import Definitions.hex_37.hex_ef.Def_TuzaBelowEightThirds_TuzaSection34_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.groupRules_weight [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (idx : Fin (greedyGroups lt).length) :
    let g := (greedyGroups lt)[idx.1]
    8 * ((groupRules lt idx).map ruleCount).sum +
      (if g.sources.card = 1 then 0 else if g.sources.card = 3 then 12 else 10) *
        2 ^ Fintype.card V ≤
      (if g.sources.card = 1 then 0 else 8 * g.sources.card) * 2 ^ Fintype.card V := by sorry
