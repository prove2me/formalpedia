-- Prove2me | Theorems.hex_87.hex_40.Thm_QuadraticPST_thm11_lower
-- name    : QuadraticPST.thm11_lower
-- status  : Proved
-- author  : @frederico.cancado
-- created : 2026-12-19T01:36:02.399+00:00
-- url     : https://prove2.me/theorems/8740bff8-a7a8-5b7d-82de-cb690fcda298
-- title:
--   Theorem 1.1 · Universal lower bounds on vertices and edges
-- statement:
--   Let $G$ be any finite simple graph, with adjacency matrix $A$, vertices $u,v$, a positive time $\tau$ and a complex phase $\gamma$ of modulus one. If $\exp(-i\tau A)e_u=\gamma e_v$, then $u$ and $v$ lie in the same component. With $d=\operatorname{dist}_G(u,v)$,
--   $$
--   |V(G)|\ge \frac{d^2}{\sqrt{2}\,\pi},\qquad |E(G)|\ge\frac{d^3}{2\pi^2}.
--   $$
--   There are no restrictions on the quotient or the time other than positivity.
-- source:
--   Cançado, Coutinho and Jung Spier (2026), Hexagon 2612.02692v1, p. 1, Theorem 1.1, lower bounds. https://github.com/frederico-cancado/quadraticPST/blob/8f0e64b582368ae7b08c6829145a46536c97c645/Paper.lean#L124-L131

import Definitions.hex_a2.hex_06.Def_QuadraticPSTModels
open Matrix Finset Asymptotics Filter Topology
open QuadraticPST
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}

theorem QuadraticPST.thm11_lower [DecidableEq V] {τ : ℝ} {γ : ℂ}
    (ht : 0 < τ) (hc : ‖γ‖ = 1)
    (hp : (NormedSpace.exp (((-Complex.I) * (τ : ℂ)) • G.adjMatrix ℂ)).mulVec
      (Pi.single u 1) = γ • (Pi.single v 1 : V → ℂ)) :
    G.Reachable u v ∧
    (G.dist u v : ℝ)^2 / (Real.sqrt 2 * Real.pi) ≤ Fintype.card V ∧
    (G.dist u v : ℝ)^3 / (2 * Real.pi^2) ≤ G.edgeFinset.card := by sorry
