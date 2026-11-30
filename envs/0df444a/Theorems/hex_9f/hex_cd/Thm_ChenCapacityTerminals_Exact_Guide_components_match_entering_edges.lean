-- Prove2me | Theorems.hex_9f.hex_cd.Thm_ChenCapacityTerminals_Exact_Guide_components_match_entering_edges
-- name    : ChenCapacityTerminals.Exact.Guide.components_match_entering_edges
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:39:57.022073+00:00
-- url     : https://prove2.me/theorems/9fcd478d-41ad-5d74-9a89-c4ab6376163c
-- title:
--   Section 2.3: the components of $T[X]$ correspond one-to-one to the guide edges entering $X$
-- statement:
--   This is the component count behind the weighted separation of Section 2.3 of the source: "The number of connected components induced by $X$ in the undirected guide is exactly its number of entering edges. Each component contains a unique highest vertex, whose parent lies outside $X$."
--
--   Let $T$ be a rooted outtree given by a parent map $\mathrm{par}$ with root $\rho$ and a depth function $\mathrm{dep}$ satisfying $\mathrm{dep}(\mathrm{par}\,v)<\mathrm{dep}(v)$ for $v\neq\rho$. Let $X$ be a finite vertex set with $\rho\notin X$. Two vertices $u,w$ are adjacent in the undirected induced guide $T[X]$ if both lie in $X$ and one is the parent of the other. Then there is a map $\mathrm{top}$ such that:
--   1. for every $v\in X$, $\mathrm{top}(v)\in X$ and $\mathrm{par}(\mathrm{top}(v))\notin X$;
--   2. two vertices $u,v\in X$ lie in the same connected component of $T[X]$ if and only if $\mathrm{top}(u)=\mathrm{top}(v)$;
--   3. the set of tops is exactly the set of heads of guide edges entering $X$:
--   $$
--   \{\mathrm{top}(v):v\in X\}=\{v\in X:\mathrm{par}(v)\notin X\}.
--   $$
--
--   So the components of $T[X]$ correspond one-to-one to the guide edges $\mathrm{par}(v)\to v$ entering $X$. This is why Lemma 2.3's bound on entering edges bounds the number of components that a separator must cut.
--
--   **Formalization Note.** Connectivity in $T[X]$ is `Relation.ReflTransGen` of the symmetric adjacency restricted to $X$. The companion theorem `ChenCapacityTerminals.Exact.Guide.unique_highest_vertex` states the highest-ancestor property in iterate form.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2.3, 'Weighted separation and implementation' (p. 5): 'The number of connected components induced by X in the undirected guide is exactly its number of entering edges. Each component contains a unique highest vertex, whose parent lies outside X.'

import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Image
import Mathlib.Tactic

set_option autoImplicit false

open Finset

namespace ChenCapacityTerminals.Exact.Guide

theorem components_match_entering_edges {V : Type} [DecidableEq V] (par : V → V) (ρ : V) (dep : V → ℕ)
    (hdep : ∀ v, v ≠ ρ → dep (par v) < dep v) (X : Finset V) (hρ : ρ ∉ X) :
    -- adjacency of the undirected guide induced on X
    let adj : V → V → Prop := fun u w => u ∈ X ∧ w ∈ X ∧ (par u = w ∨ par w = u)
    ∃ top : V → V,
      -- every vertex of X has a top in X whose parent lies outside X ...
      (∀ v ∈ X, top v ∈ X ∧ par (top v) ∉ X) ∧
      -- ... two vertices of X are connected in T[X] iff they have the same top ...
      (∀ u ∈ X, ∀ v ∈ X, Relation.ReflTransGen adj u v ↔ top u = top v) ∧
      -- ... and the tops are exactly the heads of the guide edges entering X, so the components
      -- of T[X] correspond one-to-one to its entering edges
      X.image top = X.filter (fun v => par v ∉ X) := by sorry

end ChenCapacityTerminals.Exact.Guide
