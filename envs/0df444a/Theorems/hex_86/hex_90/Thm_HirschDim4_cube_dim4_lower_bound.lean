-- Prove2me | Theorems.hex_86.hex_90.Thm_HirschDim4_cube_dim4_lower_bound
-- name    : HirschDim4.cube_dim4_lower_bound
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T08:52:46.767481+00:00
-- url     : https://prove2.me/theorems/86908eca-e5da-5ab5-aea7-8ed1d5a0d784
-- title:
--   The 4-cube is Hirsch-sharp: 8 facets, opposite vertices at distance ≥ 4 (= 8 − 4)
-- statement:
--   The 4-cube $[0,1]^4$ is **Hirsch-sharp**: it is a bounded, full-dimensional polytope in $\mathbb{R}^4$ with $8$ facets, and the two opposite vertices $0 = (0,0,0,0)$ and $\mathbf{1} = (1,1,1,1)$ are at combinatorial distance *at least* $4 = 8 - 4$ in its vertex–edge graph. Concretely, there are eight integer rows (the four normals $e_i$ with right-hand side $1$ and the four normals $-e_i$ with right-hand side $0$) whose polyhedron is bounded and full-dimensional, each row is irredundant, and no walk of fewer than four edge steps joins the two opposite vertices. This is the lower-bound half of $H(8,4) = 4$; the upper bound $H(8,4) \le 4$ (Klee 1966) is the separate mission theorem `HirschDim4.h8_4_bound` and is not proved here. The cube is the trivial Hirsch-sharp case $n = 2d$ (a bounded $0/1$-polytope), as opposed to the Klee–Walkup base case $Q_4$ with $9$ facets.
--
--   **Formalization Note.** The statement formalizes the lower bound only: `∀ k < 4, ¬ Reach (Hpoly a b) k u v` says the distance is at least $4$. That the distance is at most $4$ (every edge of the cube flips one coordinate, so the diameter is exactly $4$) is not part of this statement; the general upper bound for bounded $0/1$-polytopes is the proved theorem `Hirsch.naddef_zero_one_bound`.
-- source:
--   Derived component — the 4-cube is the classical Hirsch-sharp example. V. Klee, "Paths on polyhedra. II", Pacific J. Math. 17 (1966) 249–262, doi:10.2140/pjm.1966.17.249; Klee–Walkup, Acta Math. 117 (1967) 53–78; Kim & Santos, "An update on the Hirsch conjecture", arXiv:0907.1186, Thm 2.2 and §1/§3.4. No theorem in these sources states this Lean statement verbatim.

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_0e.hex_bb.Def_SantosHirsch_Counter_Setting

open scoped RealInnerProductSpace

namespace HirschDim4

theorem cube_dim4_lower_bound :
    ∃ (a : Fin 8 → EuclideanSpace ℝ (Fin 4)) (b : Fin 8 → ℝ)
      (u v : EuclideanSpace ℝ (Fin 4)),
      Bornology.IsBounded (Hirsch.Hpoly a b) ∧
      SantosHirsch.Counter.IsFacetPresentation a b ∧
      u ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b) ∧
      v ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b) ∧
      ∀ k < 4, ¬ Hirsch.Reach (Hirsch.Hpoly a b) k u v := by sorry

end HirschDim4
