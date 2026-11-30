-- Prove2me | Theorems.hex_88.hex_1a.Thm_ChangingCache_UpperBound_lru_stack_property
-- name    : ChangingCache.UpperBound.lru_stack_property
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T07:05:09.883576+00:00
-- url     : https://prove2.me/theorems/881af653-2888-4a53-8e39-497e04fbbb9a
-- title:
--   LRU stack property under a changing capacity
-- statement:
--   **Stack property of LRU under a changing capacity.**
--
--   Let $C:\mathbb N\to\mathbb N$ be any capacity law ($C(k)$ is LRU's capacity after $k$ misses), and let $\sigma$ be a finite request sequence. Run LRU from the empty cache over $\sigma$, and let $k$ be its number of misses. Its recency stack is the list of all pages requested so far, most recent first, and $c(k)$ is its occupancy, defined by $c(0)=0$ and $c(k+1)=\min\{C(k+1),\,c(k)+1\}$. Then:
--
--   1. the stack lists each requested page exactly once (it has no duplicates);
--   2. the cache is exactly the top $c(k)$ entries of the stack,
--   $$P_{\mathrm{LRU}}=\text{the first } c(k) \text{ entries of the stack};$$
--   3. a page is on the stack if and only if it occurs in $\sigma$.
--
--   This is the Mattson–Gecsei–Slutz–Traiger stack (inclusion) property, extended to a capacity that changes with the miss count. It reduces LRU's behaviour to stack depths: a request misses exactly when its page lies deeper than $c(k)$ in the stack (or has never been requested), so LRU's miss count depends only on the sequence of stack depths of the requests. It is the infrastructure behind Lemma 4.4 (stack-depth domination) and the reductions of Section 4.
--
--   **Formalization Note.** The stack and the cache are the `stack` and `cache` fields of `lruRun C σ`, and $c$ is `lruOccupancy C`.
-- source:
--   M. A. Bender, D. DeLayo, P. Kundu, C. McGuffey, Z. Stefankovic, Z. Wang, Caching with a Changing Cache Size, STOC 2027 submission #93, Section 3, p. 8 (the LRU stack, stack depth, and occupancy c(k)); R. L. Mattson et al., Evaluation techniques for storage hierarchies, IBM Systems Journal 9(2), 1970, https://doi.org/10.1147/sj.92.0078

import Mathlib
import Definitions.hex_17.hex_8e.Def_ChangingCache_UpperBound_Model

namespace ChangingCache.UpperBound
theorem lru_stack_property {α : Type*} [DecidableEq α] (C : ℕ → ℕ) (σ : List α) :
    (lruRun C σ).stack.Nodup ∧
      (lruRun C σ).cache = (lruRun C σ).stack.take (lruOccupancy C (lruRun C σ).misses) ∧
      ∀ x, x ∈ (lruRun C σ).stack ↔ x ∈ σ := by sorry
end ChangingCache.UpperBound
