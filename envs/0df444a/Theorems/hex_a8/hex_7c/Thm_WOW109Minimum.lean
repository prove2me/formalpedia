-- Prove2me | Theorems.hex_a8.hex_7c.Thm_WOW109Minimum
-- name    : WOW109Minimum
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T21:12:49.225581+00:00
-- url     : https://prove2.me/theorems/a87cfe9f-d351-5e42-ae52-688e4ba12eda
-- title:
--   The smallest counterexample to Written on the Wall II, Conjecture 109 has 13 vertices
-- statement:
--   Write $\alpha(G)$ for the independence number, $b(G)$ for the largest order of an induced bipartite subgraph and $r(G)$ for the Havel–Hakimi residue. Then
--   $$\min\{|V(G)|: G\text{ is connected and simple},\ 3\alpha(G)>r(G)+2b(G)\}=13.$$
--   The lower bound holds for every simple graph of order at most twelve, including disconnected graphs. The upper bound uses the known join of an independent seven-set with two disjoint triangles. The formal statement uses labelled Havel–Hakimi traces and disjoint independent colour classes.
-- source:
--   WOW109Minimum.lean, Wall109.small_order and Wall109.minimum109. Original question: E. DeLaVina, Written on the Wall II, Conjecture 109, https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture109.lean . Known 13-vertex construction: https://github.com/chelokot/wowii-109-counterexample (Scope). This result concerns global minimality.

import Definitions.hex_df.hex_53.Def_Wall109Residue

theorem WOW109Minimum : IsLeast {n : ℕ | Wall109.Bad n} 13 := by sorry
