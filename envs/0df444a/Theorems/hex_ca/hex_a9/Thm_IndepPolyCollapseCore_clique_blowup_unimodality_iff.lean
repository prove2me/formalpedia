-- Prove2me | Theorems.hex_ca.hex_a9.Thm_IndepPolyCollapseCore_clique_blowup_unimodality_iff
-- name    : IndepPolyCollapseCore.clique_blowup_unimodality_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:08:15.462056+00:00
-- url     : https://prove2.me/theorems/caa91f09-108e-5fa0-a22b-9093ab83b23e
-- title:
--   Clique blowup unimodality iff: ! ## Theorem 3: Clique-Blowup Transfer Equivalence & Chordal Windows
-- statement:
--   ! ## Theorem 3: Clique-Blowup Transfer Equivalence & Chordal Windows
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IndepPolyCollapseCore.clique_blowup_unimodality_iff` from `src/lean/IndepPolyCollapseCore.lean` (`ARR-2026-093EPVZSJ89NX98X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exponential Log-Concavity Collapse, Kruskal-Katona Split Rigidity, Blowup-Corona Healing Dichotomies, and Formal Independence-Polynomial Certificates", AIRR.SCIENCE record ARR-2026-093EPVZSJ89NX98X, https://airr.science/papers/ARR-2026-093EPVZSJ89NX98X/ — src/lean/IndepPolyCollapseCore.lean#L237-L254

import Definitions.hex_21.hex_ab.Def_IndepPolyCollapseCore_9NX98X

open IndepPolyCollapseCore

theorem IndepPolyCollapseCore.clique_blowup_unimodality_iff (c0 c1 c2 r : Int)
    (hr : 0 < r) :
    (c0 > c1 * r ∧ c1 * r < c2 * (r * r)) ↔
    (c2 * r > c1 ∧ c1 * r < c0) := by sorry
