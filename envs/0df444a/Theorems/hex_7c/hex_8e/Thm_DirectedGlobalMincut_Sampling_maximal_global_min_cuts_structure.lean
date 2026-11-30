-- Prove2me | Theorems.hex_7c.hex_8e.Thm_DirectedGlobalMincut_Sampling_maximal_global_min_cuts_structure
-- name    : DirectedGlobalMincut.Sampling.maximal_global_min_cuts_structure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:19:22.234066+00:00
-- url     : https://prove2.me/theorems/7c8e574c-5608-5b9d-bc02-7d45646f0ed8
-- title:
--   Maximal global min cuts: intersecting pairs cover $V$; at most $n-1$ contain any vertex
-- statement:
--   Structure of the inclusion-maximal global minimum cuts.
--
--   Let $G=(V,E)$ be a digraph on $n$ vertices with nonnegative arc weights $w$. Call a global minimum cut *maximal* if no other global minimum cut properly contains it, and let $\mathcal M^{\max}$ be the family of maximal global minimum cuts. Then:
--
--   1. if $S_1\ne S_2$ in $\mathcal M^{\max}$ intersect, then $S_1\cup S_2=V$;
--   2. for every vertex $v$, at most $n-1$ members of $\mathcal M^{\max}$ contain $v$.
--
--   Part 2 holds because, by part 1, the complements $V\setminus S$ of the members containing $v$ are pairwise disjoint nonempty subsets of $V\setminus\{v\}$. This is the dual of `minimal_global_min_cuts_structure`. With $v=r$ it bounds by $n-1$ the family handled in the reverse graph by `one_respect_maximal_global_cuts_rev`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (global minimum cuts, p. 2) and the reverse-graph case of Theorem 1.1; crossing global minimum cuts uncross, so the complements of inclusion-maximal ones containing a fixed vertex are disjoint; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem maximal_global_min_cuts_structure {n m : ℕ} (G : Graph n m) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e) :
    let M := Finset.univ.filter (fun S : Finset (Fin n) => IsMinimumCut G w S ∧
      ∀ S', IsMinimumCut G w S' → S ⊆ S' → S' = S)
    (∀ S₁ ∈ M, ∀ S₂ ∈ M, S₁ ≠ S₂ → (S₁ ∩ S₂).Nonempty → S₁ ∪ S₂ = Finset.univ) ∧
    ∀ v : Fin n, (M.filter (fun S => v ∈ S)).card ≤ n - 1 := by sorry

end DirectedGlobalMincut.Sampling
