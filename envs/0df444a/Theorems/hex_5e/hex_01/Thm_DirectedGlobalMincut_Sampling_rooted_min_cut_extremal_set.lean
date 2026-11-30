-- Prove2me | Theorems.hex_5e.hex_01.Thm_DirectedGlobalMincut_Sampling_rooted_min_cut_extremal_set
-- name    : DirectedGlobalMincut.Sampling.rooted_min_cut_extremal_set
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:29:43.323624+00:00
-- url     : https://prove2.me/theorems/5e0121b3-3a02-5811-84bb-a04bd5aec7f0
-- title:
--   Smallest and largest rooted min cuts containing a nonempty set $X$
-- statement:
--   Smallest and largest rooted minimum cuts containing a given vertex set.
--
--   Let $G=(V,E)$ be a digraph with root $r$ and nonnegative arc weights $w$. Let $X\subseteq V$ be nonempty, and suppose some rooted minimum cut contains $X$. Then there are rooted minimum cuts $S_0\supseteq X$ and $S_1\supseteq X$ such that every rooted minimum cut $S\supseteq X$ satisfies
--   $$S_0\subseteq S\subseteq S_1 .$$
--
--   The rooted minimum cuts containing $X$ all share the vertices of $X$, so by `rooted_min_cuts_lattice` they are closed under intersection and union. $S_0$ is the intersection of all of them and $S_1$ is the union. This generalizes `rooted_min_cut_extremal` from a single vertex to an arbitrary nonempty set.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (rooted minimum cuts, p. 2); smallest and largest rooted minimum cuts containing a prescribed nonempty vertex set, via uncrossing; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem rooted_min_cut_extremal_set {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (X : Finset (Fin n)) (hX : X.Nonempty) (hex : ∃ S, IsRootedMinimum G w r S ∧ X ⊆ S) :
    ∃ S₀ S₁, IsRootedMinimum G w r S₀ ∧ X ⊆ S₀ ∧ IsRootedMinimum G w r S₁ ∧ X ⊆ S₁ ∧
      ∀ S, IsRootedMinimum G w r S → X ⊆ S → S₀ ⊆ S ∧ S ⊆ S₁ := by sorry

end DirectedGlobalMincut.Sampling
