-- Prove2me | Theorems.hex_4d.hex_33.Thm_DirectedGlobalMincut_Sampling_global_min_cuts_uncross
-- name    : DirectedGlobalMincut.Sampling.global_min_cuts_uncross
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:36:52.823302+00:00
-- url     : https://prove2.me/theorems/4d33b1ed-ab8e-59ea-abbc-96d591632b3c
-- title:
--   Crossing global minimum cuts uncross into global minimum cuts
-- statement:
--   Crossing global minimum cuts uncross.
--
--   Let $G=(V,E)$ be a digraph with nonnegative weights $w$, and call $S\subseteq V$ a cut if $\emptyset\neq S\neq V$; its weight is $w(\delta^-(S))$. Let $S_1,S_2$ be global minimum cuts that cross, i.e. $S_1\cap S_2\neq\emptyset$ and $S_1\cup S_2\neq V$. Then $S_1\cap S_2$ and $S_1\cup S_2$ are also global minimum cuts.
--
--   This follows from submodularity of the in-cut function (`in_cut_submodular`). It is the directed analogue of the crossing structure of minimum cuts, and it complements the rooted version (`rooted_min_cuts_lattice`) used for the rooted subproblems of Section 2.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 1 (the directed minimum cut problem, p. 1) and Section 2 (p. 2): global minimum cuts S_1, S_2 of a digraph that cross (S_1 meets S_2 and S_1 union S_2 is not V) uncross into the global minimum cuts S_1 intersect S_2 and S_1 union S_2; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem global_min_cuts_uncross {n m : ℕ} (G : Graph n m) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (S₁ S₂ : Finset (Fin n)) (h₁ : IsMinimumCut G w S₁) (h₂ : IsMinimumCut G w S₂)
    (hne : (S₁ ∩ S₂).Nonempty) (hnu : S₁ ∪ S₂ ≠ Finset.univ) :
    IsMinimumCut G w (S₁ ∩ S₂) ∧ IsMinimumCut G w (S₁ ∪ S₂) := by sorry

end DirectedGlobalMincut.Sampling
