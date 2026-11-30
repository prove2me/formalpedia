-- Prove2me | Theorems.hex_a6.hex_b2.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_singletons
-- name    : DirectedGlobalMincut.Sampling.arborescence_polytope_singletons
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:02:48.890869+00:00
-- url     : https://prove2.me/theorems/a6b2b893-bfe7-588a-910f-85e0861a18f0
-- title:
--   On $A_r$: loops have mass $0$ and $x(\delta^-(v))=[v\ne r]$
-- statement:
--   Loops carry no mass on the arborescence polytope, and every non-root vertex has fractional in-degree one.
--
--   Let $G=(V,E)$ be a digraph with root $r$; parallel arcs and loops are allowed. Let $A_r$ be the arborescence polytope, the convex hull of the incidence vectors of spanning $r$-arborescences. For every $x\in A_r$ and every vertex $v$:
--
--   1. $x_e=0$ for every loop $e$ at $v$ (an arc with tail and head both equal to $v$);
--   2. the mass entering $v$ from other vertices is
--   $$x(\delta^-(\{v\}))=\begin{cases}0,& v=r,\\ 1,& v\ne r.\end{cases}$$
--
--   These are the singleton cases of the identities $x(\delta^-(S))+x(E(S))=|S|$ (for $r\notin S$) and $=|S|-1$ (for $r\in S$). The singleton rooted cuts $\{v\}$ have expected crossing number exactly $1$, so a random arborescence with marginals $x$ $1$-respects them with probability $1$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (arborescence polytope A_r = conv{1_T}, p. 2); parallel arcs and loops allowed (Section 1); singleton in-degree constraints and vanishing loop mass on A_r; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem arborescence_polytope_singletons {n m : ℕ} (G : Graph n m) (r : Fin n) (x : Fin m → ℝ)
    (hx : x ∈ arborescencePolytope G r) (v : Fin n) :
    (∀ e, G.tail e = v → G.head e = v → x e = 0) ∧
      ∑ e ∈ G.enteringArcs {v}, x e = if v = r then 0 else 1 := by sorry

end DirectedGlobalMincut.Sampling
