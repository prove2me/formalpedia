-- Prove2me | Theorems.hex_9f.hex_5c.Thm_ChenCapacityTerminals_Exact_Cond_conditioning_test_iff
-- name    : ChenCapacityTerminals.Exact.Cond.conditioning_test_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:41:22.813091+00:00
-- url     : https://prove2.me/theorems/9f5cdc64-7b3d-5c00-af29-76120fb1c1d3
-- title:
--   Corollary 4.1 test: augmented cuts $\ge \eta b(N)$ iff $f(X)\ge\eta b(X)$ for all $X$
-- statement:
--   This is the comparison step behind the one-flow conditioning test after Corollary 4.1.
--
--   Let $N$ be the set of remaining nonroots of the contracted graph, let $f(X)$ be the entering capacity of $X\subseteq N$, let $b$ be the vertex masses, and let $\eta$ be the rate. Attach a supersink and an arc of capacity $\eta\,b(v)$ from each $v\in N$ to it. A cut whose ordinary sink vertices are $X\subseteq N$ has augmented value $f(X)+\eta\,b(N\setminus X)$, and the added capacities sum to $\eta\,b(N)$. Then:
--   $$\Bigl(\forall X\subseteq N:\ \eta\,b(N)\le f(X)+\eta\,b(N\setminus X)\Bigr)\iff\Bigl(\forall X\subseteq N:\ \eta\,b(X)\le f(X)\Bigr).$$
--
--   The left side says that every augmented cut is at least the total added capacity. By max-flow/min-cut, that is equivalent to a single flow from the contracted root saturating all the added arcs. The right side is the conditioning property (3) at rate $\eta$. In the paper: "A single flow from the contracted root saturates all these arcs if and only if (3) holds for every remaining set. This follows by comparing each augmented cut with the sum of all added capacities."
--
--   **Formalization Note.** $f$ is an arbitrary set function; only the additivity $b(N)=b(N\setminus X)+b(X)$ is used.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, paragraph after Corollary 4.1: 'Attach a supersink and add an arc of capacity ηd b(v) from each nonroot v to it. A single flow ... saturates all these arcs if and only if (3) holds for every remaining set. This follows by comparing each augmented cut with the sum of all added capacities.'

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Cond

open Finset in
theorem conditioning_test_iff {V : Type} [DecidableEq V] (N : Finset V) (f : Finset V → ℝ) (b : V → ℝ) (η : ℝ) :
    (∀ X ⊆ N, η * N.sum b ≤ f X + η * (N \ X).sum b) ↔ (∀ X ⊆ N, η * X.sum b ≤ f X) := by sorry

end ChenCapacityTerminals.Exact.Cond
