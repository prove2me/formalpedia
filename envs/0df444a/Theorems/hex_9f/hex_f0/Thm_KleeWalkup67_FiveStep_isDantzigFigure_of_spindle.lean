-- Prove2me | Theorems.hex_9f.hex_f0.Thm_KleeWalkup67_FiveStep_isDantzigFigure_of_spindle
-- name    : KleeWalkup67.FiveStep.isDantzigFigure_of_spindle
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T18:06:35.554631+00:00
-- url     : https://prove2.me/theorems/9ff0d728-620b-55b6-a8ba-9f07e5bc9069
-- title:
--   A spindle with 2d facets is a d-dimensional Dantzig figure
-- statement:
--   Let $a_1,\dots,a_{2d} \in \mathbb{R}^d$ and $b_1,\dots,b_{2d} \in \mathbb{R}$ present a $d$-polyhedron $P = \{x : \langle a_i, x\rangle \le b_i\}$ (nonempty interior, every inequality irredundant), and let $u \ne v$ be vertices such that **every facet contains exactly one of $u$ and $v$** (a *spindle*). Then $(P, u, v)$ is a **Dantzig figure**: $u$ and $v$ each lie on exactly $d$ facets, and no facet contains both. No boundedness is needed.
--
--   The point is the count. Each vertex of the presentation lies on at least $d$ facets (the tight normals span $\mathbb{R}^d$: the platform theorem `Hirsch.vertex_tight_rows_span`), and the spindle condition partitions the $2d$ rows between $u$ and $v$, so both counts are exactly $d$ and the two tight sets are disjoint.
--
--   **Role.** This is the glue between the platform's spindle interface (`SantosHirsch.Counter.IsSpindle`) and the Klee–Walkup Dantzig-figure interface (`KleeWalkup67.FiveStep.IsDantzigFigure`) on which `KleeWalkup67.FiveStep.proposition_4_1` and the other Dantzig-figure results are stated. It is a glue step in the spindle branch of `H(8,4) \le 4` (`LefebvreVariations.dim4_spindle_eight_facets`, which is *not* proved here).
-- source:
--   Derived statement, proved here: the interface conversion between the platform's spindle notion (SantosHirsch.Counter.IsSpindle, Def_SantosHirsch_Counter_Setting) and the Klee-Walkup Dantzig-figure notion (KleeWalkup67.FiveStep.IsDantzigFigure, V. Klee and D. W. Walkup, "The d-step conjecture for polyhedra of dimension d < 6", Acta Math. 117 (1967), Definitions p. 63) at n = 2d. The cardinality input is the platform theorem Hirsch.vertex_tight_rows_span.

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_0e.hex_bb.Def_SantosHirsch_Counter_Setting
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra

namespace KleeWalkup67.FiveStep

theorem isDantzigFigure_of_spindle {d : ℕ}
    (a : Fin (2 * d) → EuclideanSpace ℝ (Fin d)) (b : Fin (2 * d) → ℝ)
    (u v : EuclideanSpace ℝ (Fin d))
    (hfp : SantosHirsch.Counter.IsFacetPresentation a b)
    (hsp : SantosHirsch.Counter.IsSpindle a b u v) :
    IsDantzigFigure a b u v := by sorry

end KleeWalkup67.FiveStep
