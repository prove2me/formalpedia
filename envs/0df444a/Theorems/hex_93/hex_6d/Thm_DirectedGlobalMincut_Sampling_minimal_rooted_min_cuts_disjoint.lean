-- Prove2me | Theorems.hex_93.hex_6d.Thm_DirectedGlobalMincut_Sampling_minimal_rooted_min_cuts_disjoint
-- name    : DirectedGlobalMincut.Sampling.minimal_rooted_min_cuts_disjoint
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:44:11.675546+00:00
-- url     : https://prove2.me/theorems/936df235-8d41-5e8b-856a-3a4f5472ce7d
-- title:
--   Minimal rooted minimum cuts are pairwise disjoint; at most $n-1$ of them
-- statement:
--   The inclusion-minimal rooted minimum cuts are pairwise disjoint.
--
--   Let $G=(V,E)$ be a digraph on $n$ vertices with root $r$ and nonnegative weights $w$. Call a rooted minimum cut $S$ *minimal* if no other rooted minimum cut is properly contained in $S$, and let $\mathcal M$ be the family of minimal rooted minimum cuts. Then:
--
--   1. distinct members of $\mathcal M$ are disjoint;
--   2. $|\mathcal M|\le n-1$.
--
--   If two minimal rooted minimum cuts met, their intersection would be a rooted minimum cut (`rooted_min_cuts_lattice`) contained in both, so by minimality the two cuts would coincide. Since the members of $\mathcal M$ are nonempty, pairwise disjoint subsets of $V\setminus\{r\}$, there are at most $n-1$ of them. Although a digraph can have exponentially many rooted minimum cuts (`exponentially_many_min_rooted_cuts`), only linearly many are minimal.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (rooted minimum cuts, p. 2) and Theorem 2.1 (cut recovery, [CLN+22]): the inclusion-minimal rooted minimum cuts are pairwise disjoint, hence there are at most n-1 of them; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem minimal_rooted_min_cuts_disjoint {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) :
    let M := Finset.univ.filter (fun S : Finset (Fin n) => IsRootedMinimum G w r S ∧
      ∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S)
    (∀ S₁ ∈ M, ∀ S₂ ∈ M, S₁ ≠ S₂ → Disjoint S₁ S₂) ∧ M.card ≤ n - 1 := by sorry

end DirectedGlobalMincut.Sampling
