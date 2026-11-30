-- Prove2me | Theorems.hex_d3.hex_c4.Thm_ChenCapacityTerminals_Exact_Parts_unreachable_zero_cut
-- name    : ChenCapacityTerminals.Exact.Parts.unreachable_zero_cut
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:34:30.137025+00:00
-- url     : https://prove2.me/theorems/d3c45558-ba26-5f31-994c-8f7d656802dd
-- title:
--   Section 2/4: the rooted minimum cut is zero iff some vertex is unreachable from $r$ on positive arcs
-- statement:
--   This is the reachability reduction at the start of Section 2 and in the schedule of Section 4. Section 2: "If some vertices are unreachable from $r$ on positive arcs, their set has entering capacity zero. We may therefore assume $r$ reaches all vertices." Section 4: "If reachability returns a zero cut, stop."
--
--   Let a digraph on the vertex set $V_s\ni r$ have nonnegative arc capacities $c$, with every arc tail in $V_s$. Write $f(X)$ for the total capacity of arcs entering $X$, and say $v$ is reachable when there is a directed path from $r$ to $v$ along arcs of positive capacity.
--   1. The set $X$ of unreachable vertices of $V_s$ excludes $r$ and has $f(X)=0$.
--   2. There is a nonempty rooted sink side $X\subseteq V_s$ (with $r\notin X$) of capacity zero if and only if some vertex of $V_s$ is unreachable.
--
--   Hence the rooted minimum cut value $\lambda$ is zero exactly when reachability fails, and the zero cut is found by one graph search. Otherwise every nonempty rooted side has positive entering capacity.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2, first paragraph ('If some vertices are unreachable from r on positive arcs, their set has entering capacity zero'), and Section 4, 'The schedule' ('If reachability returns a zero cut, stop').

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Parts

open Finset in
theorem unreachable_zero_cut {V E : Type} [DecidableEq V] (arcs : Finset E) (tl hd : E → V) (c : E → ℝ)
    (hc : ∀ e ∈ arcs, 0 ≤ c e) (r : V) (Vs : Finset V)
    (hV : ∀ e ∈ arcs, tl e ∈ Vs) :
    -- the set X of vertices of Vs not reachable from r along positive arcs is a rooted sink side
    -- of capacity zero ...
    (∀ X : Finset V, (∀ v, v ∈ X ↔ v ∈ Vs ∧ ¬ Relation.ReflTransGen
        (fun x y => ∃ e ∈ arcs, tl e = x ∧ hd e = y ∧ 0 < c e) r v) →
      r ∉ X ∧ (arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) = 0) ∧
    -- ... and a nonempty rooted sink side of capacity zero exists iff some vertex is unreachable
    ((∃ X : Finset V, X ⊆ Vs ∧ X.Nonempty ∧ r ∉ X ∧
        (arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) = 0) ↔
      ∃ v ∈ Vs, ¬ Relation.ReflTransGen (fun x y => ∃ e ∈ arcs, tl e = x ∧ hd e = y ∧ 0 < c e) r v) := by sorry

end ChenCapacityTerminals.Exact.Parts
