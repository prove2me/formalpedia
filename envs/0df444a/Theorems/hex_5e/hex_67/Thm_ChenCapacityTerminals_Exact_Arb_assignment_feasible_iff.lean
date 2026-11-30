-- Prove2me | Theorems.hex_5e.hex_67.Thm_ChenCapacityTerminals_Exact_Arb_assignment_feasible_iff
-- name    : ChenCapacityTerminals.Exact.Arb.assignment_feasible_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:01:42.819131+00:00
-- url     : https://prove2.me/theorems/5e674eba-1555-57d9-9459-78230b9709fe
-- title:
--   Corollary 5.1: weights split with loads $\le q$ iff $c(E[U])\le q|U|$ for all $U$
-- statement:
--   This is the threshold test in the proof of Corollary 5.1: "For rational $q\ge0$, try to distribute each edge's weight between its two endpoints so that every vertex is assigned at most $q$. To test feasibility by a fixed-pair flow … If some source arc cannot be saturated, a cut in this network gives a vertex set $U$ with $c(E[U])>q|U|$, and thus $\Gamma_f>q$."
--
--   Let an undirected multigraph have edges $e$ with endpoints $x(e),y(e)$ and nonnegative weights $c_e$, and let $q\ge0$. For a vertex set $U$ write $c(E[U])$ for the total weight of edges with both endpoints in $U$. The following are equivalent.
--   1. **Feasible assignment.** Each edge can split its weight, giving $a_e\in[0,c_e]$ to $x(e)$ and $c_e-a_e$ to $y(e)$, so that every vertex is assigned at most $q$:
--   $$\sum_{e:\,x(e)=v}a_e+\sum_{e:\,y(e)=v}(c_e-a_e)\le q\quad\text{for every vertex }v .$$
--   2. **Density bound.** Every vertex set carries little internal weight:
--   $$c(E[U])\le q\,|U|\quad\text{for every vertex set }U .$$
--
--   In particular, when the assignment test fails, some $U$ has $c(E[U])>q|U|$. This is the certificate the bisection uses.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 5, proof of Corollary 5.1, threshold test of [CFL+25]: 'try to distribute each edge's weight between its two endpoints so that every vertex is assigned at most q ... If some source arc cannot be saturated, a cut in this network gives a vertex set U with c(E[U]) > q|U|'.

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open Finset

namespace ChenCapacityTerminals.Exact.Arb

theorem assignment_feasible_iff {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (x y : E → V) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) (q : ℝ) (hq : 0 ≤ q) :
    -- each edge's weight can be split between its endpoints (a e to x e, c e - a e to y e)
    -- with every vertex assigned at most q ...
    (∃ a : E → ℝ, (∀ e, 0 ≤ a e ∧ a e ≤ c e) ∧
      ∀ v, (univ.filter fun e => x e = v).sum a +
        (univ.filter fun e => y e = v).sum (fun e => c e - a e) ≤ q) ↔
    -- ... iff every vertex set U carries at most q |U| of internal weight
    ∀ U : Finset V, (univ.filter fun e => x e ∈ U ∧ y e ∈ U).sum c ≤ q * U.card := by sorry

end ChenCapacityTerminals.Exact.Arb
