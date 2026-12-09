-- Prove2me | Theorems.hex_4f.hex_c0.Thm_Cycbp_hasKPath_map_iff
-- name    : Cycbp.hasKPath_map_iff
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:29:56.767916+00:00
-- url     : https://prove2.me/theorems/4fc0aeaa-01a8-5819-aa2b-7b651e0134c5
-- title:
--   Paths on $k$ vertices are preserved and reflected by injective relabelling
-- statement:
--   Let $f:V\to W$ be an injective map, $G$ a graph on $V$, and $f(G)$ the image graph on $W$ (whose edges are the pairs $f(u)f(v)$ with $uv\in E(G)$; vertices outside $f(V)$ are isolated). Then for every $k\in\mathbb N$ and all $x,y\in V$:
--
--   $$f(G)\ \text{contains a path on exactly } k \text{ vertices from } f(x) \text{ to } f(y) \iff G\ \text{contains a path on exactly } k \text{ vertices from } x \text{ to } y.$$
--
--   This is a support lemma showing that the $C_k$-bootstrap process commutes with embeddings of the vertex set; consequently the running time is invariant under relabelling and under adding isolated vertices, which the Lean proof of Theorem 1.2 uses.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

universe u v

variable {V : Type u} {W : Type v}

theorem hasKPath_map_iff (f : V ↪ W) (G : SimpleGraph V) (k : ℕ) (x y : V) :
    HasKPath (G.map f) k (f x) (f y) ↔ HasKPath G k x y := by sorry

end Cycbp
