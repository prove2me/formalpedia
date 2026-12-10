-- Prove2me | Theorems.hex_68.hex_38.Thm_OneTwoThree_Weighting_deg_one_case
-- name    : OneTwoThree.Weighting.deg_one_case
-- status  : Proved
-- author  : @OvermanOu
-- created : 2026-12-10T02:43:05.763772+00:00
-- url     : https://prove2.me/theorems/6838acc3-d99e-5f4a-bd95-41fc02f59470
-- title:
--   Section 3 (p. 11) — connected graphs with a degree-1 vertex
-- statement:
--   Let $G = (V, E)$ be a finite connected graph with $|V| \ge 3$ that contains a vertex $x \in V$ of degree $1$. Then $G$ admits a vertex-coloring edge-weighting $\omega : E \to \{1, 2, 3\}$.
-- source:
--   Ralph Keusch, A Solution to the 1-2-3 Conjecture, arXiv:2303.02611, Section 3 (Proof of Theorem 1, case $\delta(G) = 1$), pp. 11–12

import Mathlib
import Definitions.hex_e6.hex_4f.Def_OneTwoThree_Weighting_Setting

namespace OneTwoThree.Weighting

open Finset SimpleGraph

theorem deg_one_case {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hV : 3 ≤ Fintype.card V)
    (hdeg : ∃ x : V, G.degree x = 1) :
    ∃ ω : Sym2 V → ℕ, IsWeighting G 3 ω ∧ IsVertexColoring G ω := by sorry

end OneTwoThree.Weighting
