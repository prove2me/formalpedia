-- Prove2me | Theorems.hex_76.hex_d3.Thm_DirectedGlobalMincut_Sampling_global_min_cut_extremal_exists
-- name    : DirectedGlobalMincut.Sampling.global_min_cut_extremal_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:10:29.375472+00:00
-- url     : https://prove2.me/theorems/76d3c48a-a1ff-5411-8a8e-c21dbabcb0c3
-- title:
--   Global min cuts exist; minimal ones avoid and maximal ones contain any given side
-- statement:
--   Global minimum cuts exist, and on each side of any vertex there are extremal ones.
--
--   Let $G=(V,E)$ be a digraph on $n\ge2$ vertices with real arc weights $w$. A cut is a set $\emptyset\ne S\subsetneq V$, and a global minimum cut is a cut minimizing $w(\delta^-(S))$. Then:
--
--   1. a global minimum cut exists;
--   2. for every vertex $v$, if some global minimum cut avoids $v$, then some inclusion-minimal global minimum cut avoids $v$;
--   3. for every vertex $v$, if some global minimum cut contains $v$, then some inclusion-maximal global minimum cut contains $v$.
--
--   These existence facts underlie the two cases of Theorem 1.1 with root $v=r$. The minimal cuts avoiding $r$ are 1-respected by sampling in $G$ (`one_respect_minimal_global_cuts`). The maximal cuts containing $r$ are handled in the reverse graph (`one_respect_maximal_global_cuts_rev`).
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 1-2 (global minimum cut value lambda, p. 1-2): existence of a global minimum cut for n >= 2, and of inclusion-minimal (resp. maximal) ones avoiding (resp. containing) a given vertex; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem global_min_cut_extremal_exists {n m : ℕ} (G : Graph n m) (w : Fin m → ℝ) (hn : 2 ≤ n) :
    (∃ S, IsMinimumCut G w S) ∧
    (∀ v : Fin n, (∃ S, IsMinimumCut G w S ∧ v ∉ S) →
      ∃ S, IsMinimumCut G w S ∧ v ∉ S ∧ ∀ S', IsMinimumCut G w S' → S' ⊆ S → S' = S) ∧
    (∀ v : Fin n, (∃ S, IsMinimumCut G w S ∧ v ∈ S) →
      ∃ S, IsMinimumCut G w S ∧ v ∈ S ∧ ∀ S', IsMinimumCut G w S' → S ⊆ S' → S' = S) := by sorry

end DirectedGlobalMincut.Sampling
