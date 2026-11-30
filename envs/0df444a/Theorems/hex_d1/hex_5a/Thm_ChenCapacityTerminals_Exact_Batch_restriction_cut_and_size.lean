-- Prove2me | Theorems.hex_d1.hex_5a.Thm_ChenCapacityTerminals_Exact_Batch_restriction_cut_and_size
-- name    : ChenCapacityTerminals.Exact.Batch.restriction_cut_and_size
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:26:01.593027+00:00
-- url     : https://prove2.me/theorems/d15a2a3c-3755-5393-8b27-88e41508293f
-- title:
--   Section 3: the restriction $D|_C$ preserves entering capacities in $C$ and has size $\le 1+b(C)$
-- statement:
--   This states the two properties of a restriction $D|_C$ used in Section 3.
--
--   Let $D$ be a rooted digraph with root $q$, arcs $e$ from $\mathrm{tl}(e)$ to $\mathrm{hd}(e)$, and capacities $c_e$. Let $C$ be a region of nonroots ($q\notin C$). The restriction $D|_C$ is obtained by identifying the exterior of $C$ to $q$ and dropping all loops and arcs into $q$. It keeps exactly the arcs with head in $C$, and redirects tails outside $C$ to $q$.
--
--   1. **Cut values are preserved.** For every $X\subseteq C$, the entering capacity of $X$ in $D|_C$ equals its entering capacity $f_D(X)$ in $D$.
--   2. **Size.** If every $v\in C$ carries a mass $b(v)\ge 1+\deg^-_D(v)$, then
--   $$|C|+1+|E(D|_C)|\le 1+b(C).$$
--
--   In the paper: "A subset of $C$ has exactly its old entering capacity. Its new indegree cannot exceed its old indegree when parallel arcs are coalesced. Consequently $D|_C$ has size at most $1+b(C)$, counting vertices and arcs, and inherits (3)." Inheritance of the conditioning property (3) follows from part 1.
--
--   **Formalization Note.** Parallel arcs are kept with multiplicity here; coalescing them can only decrease the arc count, so the size bound also holds for the coalesced restriction.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, paragraph before Lemma 3.1: 'For a region C of nonroots, let D|C be the graph obtained by identifying its exterior to q ... Consequently D|C has size at most 1 + b(C), counting vertices and arcs, and inherits (3).'

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Batch

open Finset in
theorem restriction_cut_and_size {V E : Type} [DecidableEq V] (arcs : Finset E) (tl hd : E → V) (c : E → ℝ)
    (q : V) (C : Finset V) (hq : q ∉ C) (b : V → ℕ)
    (hb : ∀ v ∈ C, 1 + (arcs.filter fun e => hd e = v).card ≤ b v) :
    (∀ X ⊆ C,
      ((arcs.filter fun e => hd e ∈ C).sum fun e =>
          if (if tl e ∈ C then tl e else q) ∉ X ∧ hd e ∈ X then c e else 0) =
        arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) ∧
    C.card + 1 + (arcs.filter fun e => hd e ∈ C).card ≤ 1 + ∑ v ∈ C, b v := by sorry

end ChenCapacityTerminals.Exact.Batch
