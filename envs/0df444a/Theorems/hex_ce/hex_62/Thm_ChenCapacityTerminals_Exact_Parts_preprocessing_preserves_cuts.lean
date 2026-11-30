-- Prove2me | Theorems.hex_ce.hex_62.Thm_ChenCapacityTerminals_Exact_Parts_preprocessing_preserves_cuts
-- name    : ChenCapacityTerminals.Exact.Parts.preprocessing_preserves_cuts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:57:27.131732+00:00
-- url     : https://prove2.me/theorems/ce622179-3707-5c10-aaee-6df1b206bacd
-- title:
--   Section 2 preprocessing: loop/zero/root-arc removal and parallel merging preserve rooted cuts
-- statement:
--   This is the preprocessing at the start of Section 2 ("A capacity bound for every missed sink side").
--
--   Let a digraph have arcs $e$ from $\mathrm{tl}(e)$ to $\mathrm{hd}(e)$ with nonnegative capacities $c(e)$, and let $f(X)$ be the capacity entering $X$. Then:
--
--   1. discarding loops, zero-capacity arcs and arcs entering the root $r$ leaves $f(X)$ unchanged for every rooted sink side $X$ ($r\notin X$);
--   2. merging parallel arcs with the same ordered endpoints, i.e. replacing them by one arc of their total capacity $w(u,v)$, leaves $f(X)$ unchanged for every $X$;
--   3. if $Z$ is closed under positive-arc predecessors (every positive arc with head in $Z$ has its tail in $Z$), then $f(Z)=0$. This applies to the set of vertices not reachable from $r$ on positive arcs.
--
--   So zero rooted cuts are detected by a reachability test, and afterwards one may assume that $r$ reaches every vertex.
--
--   In the paper: "Discard loops and zero-capacity arcs, merge parallel arcs with the same ordered endpoints, and for this orientation discard the arcs entering $r$. These operations preserve all rooted cut values. If some vertices are unreachable from $r$ on positive arcs, their set has entering capacity zero."
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2, first paragraph: 'Discard loops and zero-capacity arcs, merge parallel arcs with the same ordered endpoints, and for this orientation discard the arcs entering r. These operations preserve all rooted cut values. If some vertices are unreachable from r on positive arcs, their set has entering capacity zero.'

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Parts

open Finset in
theorem preprocessing_preserves_cuts {V E : Type} [DecidableEq V] (arcs : Finset E) (tl hd : E → V) (c : E → ℝ)
    (hc : ∀ e ∈ arcs, 0 ≤ c e) (r : V) :
    -- discarding loops, zero-capacity arcs and arcs entering r preserves every rooted cut value
    (∀ X : Finset V, r ∉ X →
      ((arcs.filter fun e => tl e ≠ hd e ∧ c e ≠ 0 ∧ hd e ≠ r).sum fun e =>
          if tl e ∉ X ∧ hd e ∈ X then c e else 0) =
        arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) ∧
    -- merging parallel arcs (same ordered endpoints) preserves every cut value
    (∀ X : Finset V,
      ((arcs.image fun e => (tl e, hd e)).sum fun p =>
          if p.1 ∉ X ∧ p.2 ∈ X then
            (arcs.filter fun e => (tl e, hd e) = p).sum c else 0) =
        arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) ∧
    -- a set closed under positive-arc predecessors (e.g. the vertices unreachable from r)
    -- has entering capacity zero
    (∀ Z : Finset V, (∀ e ∈ arcs, hd e ∈ Z → 0 < c e → tl e ∈ Z) →
      (arcs.sum fun e => if tl e ∉ Z ∧ hd e ∈ Z then c e else 0) = 0) := by sorry

end ChenCapacityTerminals.Exact.Parts
