-- Prove2me | Theorems.hex_5e.hex_9c.Thm_ChenCapacityTerminals_Exact_Guide_unique_highest_vertex
-- name    : ChenCapacityTerminals.Exact.Guide.unique_highest_vertex
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:48:21.440059+00:00
-- url     : https://prove2.me/theorems/5e9c98e6-1c19-597b-9868-a7fe5e9aa45c
-- title:
--   Section 2.3: each component of $T[X]$ has a unique highest vertex, whose parent lies outside $X$
-- statement:
--   This is the structural fact behind "Weighted separation and implementation" in Section 2.3: "The number of connected components induced by $X$ in the undirected guide is exactly its number of entering edges. Each component contains a unique highest vertex, whose parent lies outside $X$."
--
--   Let the guide $T$ be an out-tree rooted at the dummy root $\rho$, given by its parent map $\mathrm{par}$. Let $\mathrm{dep}$ be a depth function that strictly decreases along parents away from $\rho$. Let $X$ be a vertex set with $\rho\notin X$. Then:
--
--   1. every $v\in X$ has a highest ancestor in $X$: there is $k\ge0$ with $\mathrm{par}^i(v)\in X$ for all $i\le k$ and $\mathrm{par}^{k+1}(v)\notin X$;
--   2. this $k$ is unique;
--   3. a guide edge $\mathrm{par}(w)\to w$ inside $X$ joins two vertices with the same highest ancestor: if $k$ works for $\mathrm{par}(w)$, then $k+1$ works for $w$, and $\mathrm{par}^{k+1}(w)=\mathrm{par}^k(\mathrm{par}(w))$.
--
--   The highest ancestor $\mathrm{par}^k(v)$ is the head of a guide edge entering $X$. The components of $T[X]$ are therefore in bijection with the guide edges entering $X$, which is what lets Lemma 2.3 count components.
--
--   **Formalization Note.** The tree is encoded by `par` and `dep`, and $X$ is a `Set`. Iterated parents are `par^[i]`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2.3, 'Weighted separation and implementation': 'The number of connected components induced by X in the undirected guide is exactly its number of entering edges. Each component contains a unique highest vertex, whose parent lies outside X.'

import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Guide

theorem unique_highest_vertex {V : Type} (par : V → V) (ρ : V) (dep : V → ℕ)
    (hdep : ∀ v, v ≠ ρ → dep (par v) < dep v) (X : Set V) (hρ : ρ ∉ X) :
    -- every vertex of X has a highest ancestor in X, whose parent lies outside X
    (∀ v ∈ X, ∃ k : ℕ, (∀ i ≤ k, par^[i] v ∈ X) ∧ par^[k + 1] v ∉ X) ∧
    -- this highest ancestor is unique
    (∀ v : V, ∀ k k' : ℕ,
      ((∀ i ≤ k, par^[i] v ∈ X) ∧ par^[k + 1] v ∉ X) →
      ((∀ i ≤ k', par^[i] v ∈ X) ∧ par^[k' + 1] v ∉ X) → k = k') ∧
    -- a guide edge par w → w inside X joins vertices with the same highest ancestor
    (∀ w : V, w ∈ X → par w ∈ X → ∀ k : ℕ,
      ((∀ i ≤ k, par^[i] (par w) ∈ X) ∧ par^[k + 1] (par w) ∉ X) →
      ((∀ i ≤ k + 1, par^[i] w ∈ X) ∧ par^[k + 1 + 1] w ∉ X) ∧
        par^[k + 1] w = par^[k] (par w)) := by sorry

end ChenCapacityTerminals.Exact.Guide
