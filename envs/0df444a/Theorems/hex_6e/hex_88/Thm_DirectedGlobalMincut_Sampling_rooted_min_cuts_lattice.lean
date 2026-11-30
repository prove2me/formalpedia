-- Prove2me | Theorems.hex_6e.hex_88.Thm_DirectedGlobalMincut_Sampling_rooted_min_cuts_lattice
-- name    : DirectedGlobalMincut.Sampling.rooted_min_cuts_lattice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:02:22.368506+00:00
-- url     : https://prove2.me/theorems/6e88c7ad-17f6-5e44-a90e-b467cc1cb2fa
-- title:
--   Intersecting rooted minimum cuts are closed under $\cap$ and $\cup$
-- statement:
--   Rooted minimum cuts are closed under intersection and union.
--
--   Let $G=(V,E)$ be a digraph with root $r$ and nonnegative weights $w$. If $S_1,S_2$ are rooted minimum cuts (nonempty, $r\notin S_i$, of minimum weight $w(\delta^-(S_i))$ among rooted cuts) and $S_1\cap S_2\neq\emptyset$, then $S_1\cap S_2$ and $S_1\cup S_2$ are rooted minimum cuts.
--
--   This is the classical uncrossing property of minimum cuts and follows from submodularity of the in-cut function (`in_cut_submodular`). Consequently the rooted minimum cuts containing a fixed vertex have a unique smallest and a unique largest member.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (rooted minimum cuts, p. 2) and Theorem 2.1 (cut recovery, [CLN+22]): intersecting rooted minimum cuts are closed under intersection and union; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem rooted_min_cuts_lattice {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (S₁ S₂ : Finset (Fin n)) (h₁ : IsRootedMinimum G w r S₁)
    (h₂ : IsRootedMinimum G w r S₂) (hne : (S₁ ∩ S₂).Nonempty) :
    IsRootedMinimum G w r (S₁ ∩ S₂) ∧ IsRootedMinimum G w r (S₁ ∪ S₂) := by sorry

end DirectedGlobalMincut.Sampling
