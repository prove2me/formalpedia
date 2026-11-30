-- Prove2me | Theorems.hex_c0.hex_e1.Thm_DirectedGlobalMincut_Sampling_minimal_global_min_cuts_structure
-- name    : DirectedGlobalMincut.Sampling.minimal_global_min_cuts_structure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:39:22.90374+00:00
-- url     : https://prove2.me/theorems/c0e1bd7b-b1cc-5801-b095-252d5c135a6a
-- title:
--   Minimal global min cuts: intersecting pairs cover $V$; at most $n-1$ avoid any vertex
-- statement:
--   Structure of the inclusion-minimal global minimum cuts.
--
--   Let $G=(V,E)$ be a digraph on $n$ vertices with nonnegative arc weights $w$. A global minimum cut is a set $\emptyset\ne S\subsetneq V$ minimizing $w(\delta^-(S))$. Call it *minimal* if it properly contains no other global minimum cut, and let $\mathcal M$ be the family of minimal global minimum cuts. Then:
--
--   1. if $S_1\ne S_2$ in $\mathcal M$ intersect, then $S_1\cup S_2=V$;
--   2. for every vertex $v$, at most $n-1$ members of $\mathcal M$ avoid $v$.
--
--   Part 2 holds because the members of $\mathcal M$ avoiding $v$ are pairwise disjoint by part 1. Taking $v=r$, the minimal global minimum cuts avoiding $r$ behave like the minimal rooted minimum cuts of `minimal_rooted_min_cuts_disjoint`. This is the case handled in $G$ by the reduction of Theorem 1.1; minimum cuts containing $r$ are handled in the reverse graph.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (global minimum cuts, p. 2) and the reduction of Theorem 1.1 to rooted cuts at a vertex r; crossing global minimum cuts uncross, so inclusion-minimal ones avoiding a fixed vertex are disjoint; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem minimal_global_min_cuts_structure {n m : ℕ} (G : Graph n m) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e) :
    let M := Finset.univ.filter (fun S : Finset (Fin n) => IsMinimumCut G w S ∧
      ∀ S', IsMinimumCut G w S' → S' ⊆ S → S' = S)
    (∀ S₁ ∈ M, ∀ S₂ ∈ M, S₁ ≠ S₂ → (S₁ ∩ S₂).Nonempty → S₁ ∪ S₂ = Finset.univ) ∧
    ∀ v : Fin n, (M.filter (fun S => v ∉ S)).card ≤ n - 1 := by sorry

end DirectedGlobalMincut.Sampling
