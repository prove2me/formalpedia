-- Prove2me | Theorems.hex_b0.hex_c1.Thm_DirectedGlobalMincut_Sampling_tree_exists_iff_cuts
-- name    : DirectedGlobalMincut.Sampling.tree_exists_iff_cuts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:33:19.364377+00:00
-- url     : https://prove2.me/theorems/b0c1dfb0-fecb-4ed0-84a3-e7abfbb744cc
-- title:
--   A spanning $r$-arborescence exists iff every rooted cut has an entering arc
-- statement:
--   Existence of a spanning arborescence.
--
--   Let $G$ be a directed graph with root $r$. Then $G$ has a spanning $r$-arborescence if and only if every rooted cut is entered by some arc:
--
--   $$\exists\,T\ \text{spanning } r\text{-arborescence}\iff\forall S\ne\emptyset,\ r\notin S:\ |\delta^{\mathrm{in}}_G(S)|\ge1 .$$
--
--   Equivalently, every vertex is reachable from $r$. This is the precondition behind "starting from any arborescence $T_0$" in the proof of Theorem 1.1: when the rooted minimum cut value is positive, an initial tree exists. It is the case $k=1$ of Edmonds' arborescence packing theorem.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 1.1, p. 3: 'Starting from any arborescence T_0' (existence of an initial spanning r-arborescence when every rooted cut is entered, e.g. lambda >= 1); obtained from Edmonds' packing theorem [Edm73] with unit weights; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem tree_exists_iff_cuts {n m : ℕ} (G : Graph n m) (r : Fin n) :
    (∃ T, IsTree G r T) ↔ ∀ S, IsRootedCut r S → 1 ≤ (G.enteringArcs S).card := by sorry

end DirectedGlobalMincut.Sampling
