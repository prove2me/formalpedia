-- Prove2me | Theorems.hex_d5.hex_55.Thm_WhitneyEmbedding_exists_chain_enumeration
-- name    : WhitneyEmbedding.exists_chain_enumeration
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T09:32:34.374087+00:00
-- url     : https://prove2.me/theorems/d555594f-bba6-59cb-a347-41a8fb912c06
-- title:
--   Open covers of a connected set can be enumerated as a chain
-- statement:
--   Let $X$ be a topological space, let $C\subseteq X$ be connected, and let $A_0,A_1,\dots$ be nonempty open subsets of $X$ with $\bigcup_i A_i=C$. Then there is a surjection $\tau:\mathbb N\to\mathbb N$ such that for every $k$
--   $$A_{\tau(k+1)}\cap\bigcup_{i\le k}A_{\tau(i)}\neq\varnothing .$$
--
--   So the cover can be listed, with repetitions, in an order in which every set meets the union of the sets listed before it. This is the standard chain argument for connected spaces, used to build up a connected manifold from coordinate patches one patch at a time.
-- source:
--   D. Gale, The classification of 1-manifolds: a take-home exam, Amer. Math. Monthly 94 (1987), pp. 170-175; J. Milnor, Topology from the Differentiable Viewpoint, Appendix: Classifying 1-manifolds.

import Mathlib
open Function Filter Module Set Topology

theorem WhitneyEmbedding.exists_chain_enumeration {X : Type*} [TopologicalSpace X]
    (C : Set X) (hC : IsConnected C) (A : ℕ → Set X) (hA : ∀ i, IsOpen (A i))
    (hAne : ∀ i, (A i).Nonempty) (hAC : ⋃ i, A i = C) :
    ∃ τ : ℕ → ℕ, Surjective τ ∧ ∀ k, (A (τ (k + 1)) ∩ ⋃ i ≤ k, A (τ i)).Nonempty := by sorry
