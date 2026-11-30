-- Prove2me | Theorems.hex_b0.hex_56.Thm_ChenCapacityTerminals_Exact_Oracle_pair_max_flow_integral
-- name    : ChenCapacityTerminals.Exact.Oracle.pair_max_flow_integral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:12:47.387117+00:00
-- url     : https://prove2.me/theorems/b056f9b3-2175-53d0-a844-de6d8d744335
-- title:
--   Integral fixed-pair max flow on mission networks equals the minimum $r$-$t$ cut
-- statement:
--   This is the integral fixed-pair maximum-flow primitive used in Section 4 of the source on the mission's networks. The paper's schedule calls "one fixed-pair maximum flow" per probe, and its Corollary 2.4 certificate needs integral flows when capacities are integers. Here both are realized on the platform's network type.
--
--   Let $G$ be a valid directed multigraph on $V$ with nonnegative integer capacities and no loops, and let $r\ne t$ be vertices of $V$. Write $c(u,v)$ for the total capacity of the arc records from $u$ to $v$. Then there are a function $g:\mathbb N\times\mathbb N\to\mathbb R$, a value $\lambda$ and a set $X$ such that:
--   1. $g$ is integer-valued, and $0\le g(u,v)\le c(u,v)$ for all $u,v$;
--   2. $g$ conserves flow at every vertex of $V$ other than $r$ and $t$;
--   3. the net inflow of $g$ at $t$ equals $\lambda$;
--   4. $X$ is an $r$-to-$t$ sink side ($t\in X\subseteq V$, $r\notin X$) with $f(X)=\lambda$;
--   5. $\lambda\le f(Y)$ for every $r$-to-$t$ sink side $Y$.
--
--   $$
--   \lambda=\sum_{u\in V} g(u,t)-\sum_{w\in V} g(t,w)=f(X)=\min_{Y\ \text{an } r\text{-}t\text{ side}} f(Y).
--   $$
--
--   So an integral maximum $r$-$t$ flow exists, and its value is the minimum $r$-$t$ cut.
--
--   **Formalization Note.** $c(u,v)$ is `weight G {u} {v}`, sink sides are `PairSide G r t`, and $f$ is `cut`. The proof transfers the platform's integrality theorem for max flows through the pair-network bridge.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2 (Corollary 2.4, integral flow certificate) and Section 4 schedule ('one fixed-pair maximum flow'); integrality theorem of maximum flows (Ford-Fulkerson).

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Oracle

theorem pair_max_flow_integral (G : Network) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head)
    (hZ : ∀ e ∈ G.arcs, ∃ n : ℤ, e.capacity = n)
    (r t : ℕ) (hr : r ∈ G.vertices) (ht : t ∈ G.vertices) (hrt : r ≠ t) :
    ∃ (val : ℝ) (g : ℕ → ℕ → ℝ) (X : Finset ℕ),
      -- g is an integral r-to-t flow bounded by the pair capacities ...
      (∀ u v, ∃ n : ℤ, g u v = n) ∧
      (∀ u v, 0 ≤ g u v ∧ g u v ≤ weight G {u} {v}) ∧
      (∀ v ∈ G.vertices, v ≠ r → v ≠ t →
        (G.vertices.sum fun u => g u v) - (G.vertices.sum fun w => g v w) = 0) ∧
      -- ... of value val delivered at t ...
      (G.vertices.sum fun u => g u t) - (G.vertices.sum fun w => g t w) = val ∧
      -- ... and val is the cut value of an r-to-t sink side X, the least such value
      PairSide G r t X ∧ cut G X = val ∧
      ∀ Y : Finset ℕ, PairSide G r t Y → val ≤ cut G Y := by sorry

end ChenCapacityTerminals.Exact.Oracle
