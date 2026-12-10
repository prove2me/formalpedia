-- Prove2me | Theorems.hex_9a.hex_dc.Thm_OneTwoThree_Weighting_odd_blue_case
-- name    : OneTwoThree.Weighting.odd_blue_case
-- status  : Proved
-- author  : @OvermanOu
-- created : 2026-12-10T02:43:18.026653+00:00
-- url     : https://prove2.me/theorems/9adc5d93-d08c-5f82-b486-5a476a5ec2a0
-- title:
--   Section 3 (pp. 13–14) — odd-$|B|$ reduction after removing an edge $\{x, y\}$
-- statement:
--   Let $G = (V, E)$ be a finite graph with an edge $\{x, y\} \in E$, and let $(R, B)$ be a partition of $V \setminus \{x, y\}$ with $R$ independent, $G(R, B)[V \setminus \{x, y\}]$ connected, and $|B|$ odd. Suppose there exist $z_x \in N(x) \cap B$, $z_y \in N(y) \setminus \{x\}$, and a simple $z_x$-$z_y$-path $p$ in $G(R, B)$ whose internal vertices are adjacent to neither $x$ nor $y$. Then $G$ admits a vertex-coloring edge-weighting $\omega : E \to \{1, 2, 3\}$.
-- source:
--   Ralph Keusch, A Solution to the 1-2-3 Conjecture, arXiv:2303.02611, Section 3 (Proof of Theorem 1, Case 2: $|B|$ odd), pp. 13–14

import Mathlib
import Definitions.hex_e6.hex_4f.Def_OneTwoThree_Weighting_Setting

namespace OneTwoThree.Weighting

open Finset SimpleGraph

theorem odd_blue_case {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y)
    (R B : Finset V) (hdisj : Disjoint R B) (hunion : R ∪ B = ({x, y}ᶜ : Finset V))
    (hRindep : G.IsIndepSet (R : Set V))
    (hconn : ((G.between (R : Set V) (B : Set V)).induce ((R ∪ B : Finset V) : Set V)).Connected)
    (hBodd : Odd #B) {z_x z_y : V}
    (hzx : z_x ∈ G.neighborFinset x ∩ B)
    (hzy : z_y ∈ G.neighborFinset y \ {x})
    (p : (G.between (R : Set V) (B : Set V)).Walk z_x z_y)
    (hp : p.IsPath)
    (havoid : ∀ i, 0 < i → i < p.length → ¬ G.Adj x (p.getVert i) ∧ ¬ G.Adj y (p.getVert i)) :
    ∃ ω : Sym2 V → ℕ, IsWeighting G 3 ω ∧ IsVertexColoring G ω := by sorry

end OneTwoThree.Weighting
