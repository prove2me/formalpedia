-- Prove2me | Theorems.hex_7f.hex_75.Thm_DirectedGlobalMincut_Sampling_global_min_cuts_no_crossing_arcs
-- name    : DirectedGlobalMincut.Sampling.global_min_cuts_no_crossing_arcs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:11:29.461053+00:00
-- url     : https://prove2.me/theorems/7f75749e-aac2-55c6-ae57-70600510a0fb
-- title:
--   Crossing global min cuts: arcs between $A\setminus B$ and $B\setminus A$ have weight 0
-- statement:
--   Crossing global minimum cuts have no weighted arcs between their differences.
--
--   Let $G=(V,E)$ be a digraph with nonnegative arc weights $w$. Let $A,B$ be global minimum cuts that cross, in the sense that $A\cap B\ne\emptyset$ and $A\cup B\ne V$. Then every arc with tail in $A\setminus B$ and head in $B\setminus A$, or with tail in $B\setminus A$ and head in $A\setminus B$, has weight $0$.
--
--   This is the global-cut analogue of `rooted_min_cuts_no_crossing_arcs`. By `global_min_cuts_uncross`, $A\cap B$ and $A\cup B$ are global minimum cuts, so the correction term in `in_cut_submodular_identity` vanishes.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (global minimum cuts, p. 2); uncrossing of crossing global minimum cuts via the exact submodularity identity; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem global_min_cuts_no_crossing_arcs {n m : ℕ} (G : Graph n m) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (A B : Finset (Fin n)) (hA : IsMinimumCut G w A) (hB : IsMinimumCut G w B)
    (hne : (A ∩ B).Nonempty) (hnu : A ∪ B ≠ Finset.univ) :
    ∀ e ∈ G.arcs, ((G.tail e ∈ A \ B ∧ G.head e ∈ B \ A) ∨
      (G.tail e ∈ B \ A ∧ G.head e ∈ A \ B)) → w e = 0 := by sorry

end DirectedGlobalMincut.Sampling
