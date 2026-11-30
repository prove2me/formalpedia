-- Prove2me | Theorems.hex_b3.hex_c8.Thm_FacilityIncompatibilities_UniformMatroid_LS_matroid_local_max
-- name    : FacilityIncompatibilities.UniformMatroid.LS.matroid_local_max
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:51:44.720129+00:00
-- url     : https://prove2.me/theorems/b3c8828c-7fea-45ab-bfb0-1e941ad3b2b8
-- title:
--   Local optimality of a weighted independent set implies global optimality
-- statement:
--   Let $M$ be a matroid, $G$ a finite set, $F\subseteq G$ independent, and $w:\alpha\to\mathbb Z$ a weight such that
--
--   1. $w(y)\ge 0$ for $y\in F$;
--   2. $w(x)\le 0$ whenever $x\in G\setminus F$ and $F+x$ is independent;
--   3. $w(x)\le w(y)$ whenever $x\in G\setminus F$, $y\in F$ and $F-y+x$ is independent.
--
--   Then $F$ has maximum weight among the independent subsets of $G$:
--   $$\sum_{j\in T} w(j)\le\sum_{j\in F}w(j)\qquad\text{for every independent } T\subseteq G.$$
--
--   This local-to-global criterion certifies that each fibre of the evaluation algorithm is a maximum-weight independent set for its price-dependent weights.
-- source:
--   Schrijver, Combinatorial Optimization (2003), Thm 40.1 / §40.2 (greedy optimality, local exchange characterization)

import Mathlib
set_option autoImplicit false

namespace FacilityIncompatibilities.UniformMatroid.LS

theorem matroid_local_max {α : Type*} [DecidableEq α] (M : Matroid α) (hE : M.E = Set.univ)
    (G F : Finset α) (hFG : F ⊆ G) (hF : M.Indep (F : Set α)) (w : α → ℤ)
    (h1 : ∀ y ∈ F, 0 ≤ w y)
    (h2 : ∀ x ∈ G, x ∉ F → M.Indep (↑(insert x F) : Set α) → w x ≤ 0)
    (h3 : ∀ x ∈ G, x ∉ F → ∀ y ∈ F, M.Indep (↑(insert x (F.erase y)) : Set α) → w x ≤ w y) :
    ∀ T ⊆ G, M.Indep (T : Set α) → ∑ j ∈ T, w j ≤ ∑ j ∈ F, w j := by sorry

end FacilityIncompatibilities.UniformMatroid.LS
