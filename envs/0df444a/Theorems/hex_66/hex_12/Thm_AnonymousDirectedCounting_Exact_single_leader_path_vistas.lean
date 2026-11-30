-- Prove2me | Theorems.hex_66.hex_12.Thm_AnonymousDirectedCounting_Exact_single_leader_path_vistas
-- name    : AnonymousDirectedCounting.Exact.single_leader_path_vistas
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:22:35.471546+00:00
-- url     : https://prove2.me/theorems/661265b9-7163-4823-af3c-04633b3af019
-- title:
--   Lower bound for $\ell=1<n$: two paths with a terminal loop
-- statement:
--   This is the lower-bound construction of Appendix D for the case of a unique leader.
--
--   For every $n\ge2$ there are admissible dynamic networks $G$ on $n$ agents and $G'$ on $n+1$ agents, each with exactly one leader, and agents $x$ of $G$ and $x'$ of $G'$, such that the round-$t$ vistas of $x$ and $x'$ coincide for every $0\le t\le 2n-2$.
--
--   In the source, for $m\ge2$ the network $P^\circ_m$ is the static bidirected path $x_0,x_1,\dots,x_{m-1}$ whose unique leader is $x_0$ and whose other endpoint $x_{m-1}$ carries one self-loop; one takes $G=P^\circ_n$, $G'=P^\circ_{n+1}$ and observes the leaders $x_0$. Until round $n-1$ the loop at the shorter endpoint returns the same vista as the continuing edge of the longer path; the first difference appears there at round $n$ and needs $n-1$ further rounds to reach the leader. Hence a single-leader Counting algorithm cannot terminate before round $2n-1$.
--
--   **Formalization Note** The vista of an agent at round $t$ is the value `history G t x : History t`.
-- source:
--   Di Luna, Viglietta, STOC 2027 submission #455, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/455.pdf, Appendix D, printed p. 21 (PDF p. 23), 'Case ℓ = 1' (construction also in reference [13])

import Mathlib
import Definitions.hex_a7.hex_c4.Def_AnonymousDirectedCounting_Exact_Protocols
import Definitions.hex_b3.hex_23.Def_AnonymousDirectedCounting_Exact_LocalCost

set_option autoImplicit false

universe u

namespace AnonymousDirectedCounting.Exact

theorem single_leader_path_vistas (n : ℕ) (hn : 2 ≤ n) :
    ∃ (G : NetworkModel n) (G' : NetworkModel (n + 1)) (x : Fin n) (x' : Fin (n + 1)),
      Admissible G ∧ Admissible G' ∧ G.leaders.card = 1 ∧ G'.leaders.card = 1 ∧
      ∀ t : ℕ, t ≤ 2 * n - 2 → history G t x = history G' t x' := by sorry

end AnonymousDirectedCounting.Exact
