-- Prove2me | Theorems.hex_91.hex_93.Thm_ChenCapacityTerminals_Exact_Arb_integral_assignment_iff
-- name    : ChenCapacityTerminals.Exact.Arb.integral_assignment_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:35:19.355888+00:00
-- url     : https://prove2.me/theorems/9193429d-2b63-59f8-9e7e-d37dff06ac90
-- title:
--   Corollary 5.1: integral shares with loads $\le q$ exist iff $c(E[U])\le q|U|$ for all $U$
-- statement:
--   This is the integrality step in the proof of Corollary 5.1: "After clearing the denominator, choose an integral maximum flow in the assignment network. Its assigned shares in scaled units are integers, so the directed network also satisfies the capacity hypothesis."
--
--   Let an undirected multigraph have edges $e$ with endpoints $x(e),y(e)$ and nonnegative **integer** weights $c_e$, and let $q\ge0$ be an integer, as after clearing the denominator. For a vertex set $U$ write $c(E[U])$ for the total weight of edges inside $U$. The following are equivalent.
--   1. **Integral assignment.** Each edge can split its weight into integer shares, $a_e\in\{0,\dots,c_e\}$ to $x(e)$ and $c_e-a_e$ to $y(e)$, so that every vertex is assigned at most $q$:
--   $$\sum_{e:\,x(e)=v}a_e+\sum_{e:\,y(e)=v}(c_e-a_e)\le q\quad\text{for every vertex }v .$$
--   2. **Density bound.** Every vertex set satisfies
--   $$c(E[U])\le q\,|U| .$$
--
--   Integral shares make the directed network of the second phase, in which each share is directed to its endpoint, integral as well.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 5, proof of Corollary 5.1: 'After clearing the denominator, choose an integral maximum flow in the assignment network. Its assigned shares in scaled units are integers'.

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open Finset

namespace ChenCapacityTerminals.Exact.Arb

theorem integral_assignment_iff {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (x y : E → V) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) (q : ℝ) (hq : 0 ≤ q)
    (hcZ : ∀ e, ∃ n : ℤ, c e = n) (hqZ : ∃ n : ℤ, q = n) :
    -- with integral weights and threshold, each edge's weight can be split into integral shares
    -- (a e to x e, c e - a e to y e) with every vertex assigned at most q ...
    (∃ a : E → ℝ, (∀ e, 0 ≤ a e ∧ a e ≤ c e ∧ ∃ n : ℤ, a e = n) ∧
      ∀ v, (univ.filter fun e => x e = v).sum a +
        (univ.filter fun e => y e = v).sum (fun e => c e - a e) ≤ q) ↔
    -- ... iff every vertex set U carries at most q |U| of internal weight
    ∀ U : Finset V, (univ.filter fun e => x e ∈ U ∧ y e ∈ U).sum c ≤ q * U.card := by sorry

end ChenCapacityTerminals.Exact.Arb
