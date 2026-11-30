-- Prove2me | Theorems.hex_ca.hex_6f.Thm_DirectedGlobalMincut_Sampling_in_cut_submodular
-- name    : DirectedGlobalMincut.Sampling.in_cut_submodular
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:56:20.262011+00:00
-- url     : https://prove2.me/theorems/ca6f529c-69b0-5fef-951b-35f458883562
-- title:
--   Submodularity of $S\mapsto w(\delta^-(S))$
-- statement:
--   Submodularity of the in-cut function.
--
--   Let $G=(V,E)$ be a digraph with nonnegative arc weights $w$, and for $S\subseteq V$ let $w(\delta^-(S))$ be the total weight of the arcs of $G$ with tail outside $S$ and head inside $S$. Then for all $A,B\subseteq V$,
--   $$w(\delta^-(A\cap B))+w(\delta^-(A\cup B))\le w(\delta^-(A))+w(\delta^-(B)).$$
--
--   This is the basic uncrossing inequality for directed cuts. It implies that minimum rooted cuts with a common vertex are closed under intersection and union (`rooted_min_cuts_lattice`, `one_respected_min_cuts_lattice`), which is the structure behind cut recovery (Theorem 2.1).
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (cuts and the weight w(delta^-(S)), p. 2) and Theorem 2.1 (cut recovery, [CLN+22]): the in-cut function S -> w(delta^-(S)) of a digraph with nonnegative weights is submodular; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem in_cut_submodular {n m : ℕ} (G : Graph n m) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (A B : Finset (Fin n)) :
    cutWeight G w (A ∩ B) + cutWeight G w (A ∪ B) ≤ cutWeight G w A + cutWeight G w B := by sorry

end DirectedGlobalMincut.Sampling
