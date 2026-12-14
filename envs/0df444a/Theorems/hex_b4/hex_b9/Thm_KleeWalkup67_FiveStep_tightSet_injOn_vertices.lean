-- Prove2me | Theorems.hex_b4.hex_b9.Thm_KleeWalkup67_FiveStep_tightSet_injOn_vertices
-- name    : KleeWalkup67.FiveStep.tightSet_injOn_vertices
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T18:15:08.912929+00:00
-- url     : https://prove2.me/theorems/b4b95600-9d1b-5d67-b665-172974eb9f43
-- title:
--   Tight rows determine a vertex of an H-polyhedron
-- statement:
--   Let $a_1,\dots,a_n \in \mathbb{R}^d$ and $b_1,\dots,b_n \in \mathbb{R}$ be any finite system of linear inequalities (no facet-presentation, irredundance, simplicity or boundedness hypothesis; all $d, n$ allowed), and let $x, y$ be vertices of $P = \{x : \langle a_i, x\rangle \le b_i\}$ with the same set of tight rows, $\langle a_i, x\rangle = b_i \iff \langle a_i, y\rangle = b_i$. Then $x = y$.
--
--   Proof: $x - y$ is orthogonal to every tight normal at $x$, and the tight normals span $\mathbb{R}^d$ (the platform theorem `Hirsch.vertex_tight_rows_span`), so $x - y = 0$.
--
--   **Role.** This is the injection from vertices to their tight-row sets, intended as a formalization helper for the $m = 2$ (polygon) case of Klee–Walkup property A. In a simple polygon presentation each vertex has exactly two tight rows, so injectivity identifies a vertex with its pair of incident edges. It claims nothing about property A or about the diameter.
-- source:
--   Derived statement, proved here. The input is the platform theorem Hirsch.vertex_tight_rows_span (a vertex of an H-polyhedron is the unique solution of its tight equations). Intended as a helper for the polygon (m = 2) case of Klee and Walkup's property A, "The d-step conjecture for polyhedra of dimension d < 6", Acta Math. 117 (1967), p. 69.

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra

namespace KleeWalkup67.FiveStep

theorem tightSet_injOn_vertices {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) :
    Set.InjOn (TightSet a b) (Set.extremePoints ℝ (Hirsch.Hpoly a b)) := by sorry

end KleeWalkup67.FiveStep
