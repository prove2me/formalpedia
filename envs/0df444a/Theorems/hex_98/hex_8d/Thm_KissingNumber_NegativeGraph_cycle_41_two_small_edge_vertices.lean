-- Prove2me | Theorems.hex_98.hex_8d.Thm_KissingNumber_NegativeGraph_cycle_41_two_small_edge_vertices
-- name    : KissingNumber.NegativeGraph.cycle_41_two_small_edge_vertices
-- status  : Proved
-- author  : @studer
-- created : 2026-12-14T19:33:58.164002+00:00
-- url     : https://prove2.me/theorems/988d2810-15ef-5b09-87fe-4ee0fc985237
-- title:
--   At most one vertex with two small edges in the 41-cycle case
-- statement:
--   Label 41 unit vectors in $\mathbb R^5$ by a cycle. Assume each pair of distinct nonconsecutive labels has absolute inner product at most $1/2+1/250000$. Then at most one label has both incident cycle edges satisfying
--
--   $$
--   |\langle x_i,x_j\rangle|\le \frac{726}{1000}.
--   $$
--
--   The hypothesis holds when the robust negative graph of a hypothetical 41-point kissing configuration is a cycle, with edges at inner product below $-(1/2+1/250000)$. The conclusion constrains the placement of weaker edges in this case.
-- source:
--   Original supporting lemma for the Prove2Me dimension-five kissing number project. https://prove2.me/theorems/d0c2e77c-119b-44ea-8bc9-e0d35d82b7a1

import Definitions.hex_77.hex_0a.Def_KissingNumber
open scoped BigOperators InnerProductSpace

theorem KissingNumber.NegativeGraph.cycle_41_two_small_edge_vertices (x : Fin 41 → Fin 5 → ℝ) (hx : ∀ i, (∑ k, x i k * x i k) = 1) :
    let adjacent : Fin 41 → Fin 41 → Prop := fun a b =>
      (a.val+1)%41 = b.val ∨ (b.val+1)%41 = a.val
    (∀ a b, a ≠ b → ¬adjacent a b → |∑ k, x a k * x b k| ≤ 1/2+1/250000) →
    ∀ v w, (∀ t, adjacent t v → |∑ k, x t k * x v k| ≤ 726/1000) →
      (∀ t, adjacent t w → |∑ k, x t k * x w k| ≤ 726/1000) → v = w := by sorry
