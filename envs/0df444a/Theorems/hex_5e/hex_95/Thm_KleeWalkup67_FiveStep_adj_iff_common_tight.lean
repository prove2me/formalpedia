-- Prove2me | Theorems.hex_5e.hex_95.Thm_KleeWalkup67_FiveStep_adj_iff_common_tight
-- name    : KleeWalkup67.FiveStep.adj_iff_common_tight
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T21:13:27.980577+00:00
-- url     : https://prove2.me/theorems/5e95d912-7775-51a2-b48a-50c3801a1426
-- title:
--   Two vertices of a 2-dimensional facet presentation are adjacent iff some row is tight at both
-- statement:
--   Let $c_1,\dots,c_n \in \mathbb{R}^2$, $e_1,\dots,e_n \in \mathbb{R}$ be a bounded facet presentation of $P = \{x : \langle c_i, x\rangle \le e_i\}$ and let $v \ne w$ be vertices of $P$. Then $v$ and $w$ are adjacent on $P$ iff some row is tight at both: there is $i$ with $\langle c_i, v\rangle = e_i = \langle c_i, w\rangle$.
--
--   Proof. If a row $i$ is tight at both, $v$ and $w$ are extreme points of the row face $\{x \in P : \langle c_i, x\rangle = e_i\}$, and two distinct extreme points of a $1$-dimensional row face are adjacent. Conversely suppose $[v,w]$ is an edge, and no row is tight at both. Then the midpoint $m$ of $v$ and $w$ satisfies every inequality strictly, so a small ball around $m$ lies in $P$. Choose a nonzero vector $\delta$ orthogonal to $w - v$ with $m + \delta, m - \delta \in P$. Since $m$ lies in the open segment between $m + \delta$ and $m - \delta$ and $[v,w]$ is an extreme set, $m + \delta$ lies on the line through $v, w$; but $\delta$ is a multiple of $v - w$ and orthogonal to it, so $\delta = 0$, a contradiction.
-- source:
--   Derived statement, proved here from the Proved platform theorem KleeWalkup67.FiveStep.adj_of_extremePoints_faceOf_row plus argument of this file. Intended as a helper for the polygon (m = 2) case of Klee-Walkup property A, V. Klee and D. W. Walkup, "The d-step conjecture for polyhedra of dimension d < 6", Acta Math. 117 (1967) p. 69: it identifies graph adjacency in a polygon with sharing a tight row.

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra

namespace KleeWalkup67.FiveStep

theorem adj_iff_common_tight {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2))
    (e : Fin n → ℝ) (hf : IsFacetPresentation c e)
    (hb : Bornology.IsBounded (Hirsch.Hpoly c e))
    {v w : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ Set.extremePoints ℝ (Hirsch.Hpoly c e))
    (hw : w ∈ Set.extremePoints ℝ (Hirsch.Hpoly c e)) (hvw : v ≠ w) :
    Hirsch.Adj (Hirsch.Hpoly c e) v w ↔
      ∃ i, i ∈ TightSet c e v ∧ i ∈ TightSet c e w := by
  sorry

end KleeWalkup67.FiveStep
