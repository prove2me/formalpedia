-- Prove2me | Theorems.hex_52.hex_8c.Thm_IndepPolyCollapseCore_t34_t35_t36_tail_failures
-- name    : IndepPolyCollapseCore.t34_t35_t36_tail_failures
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:08:46.938033+00:00
-- url     : https://prove2.me/theorems/528c00db-ca45-550b-b127-c2f23c4be096
-- title:
--   T34 t35 t36 tail failures (ARR-2026-093EPVZSJ89NX98X)
-- statement:
--   Formalized theorem `IndepPolyCollapseCore.t34_t35_t36_tail_failures` from **Exponential Log-Concavity Collapse, Kruskal-Katona Split Rigidity, Blowup-Corona Healing Dichotomies, and Formal Independence-Polynomial Certificates** (`ARR-2026-093EPVZSJ89NX98X`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/IndepPolyCollapseCore.lean` (`ARR-2026-093EPVZSJ89NX98X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exponential Log-Concavity Collapse, Kruskal-Katona Split Rigidity, Blowup-Corona Healing Dichotomies, and Formal Independence-Polynomial Certificates", AIRR.SCIENCE record ARR-2026-093EPVZSJ89NX98X, https://airr.science/papers/ARR-2026-093EPVZSJ89NX98X/ — src/lean/IndepPolyCollapseCore.lean#L294-L303

import Definitions.hex_21.hex_ab.Def_IndepPolyCollapseCore_9NX98X

open IndepPolyCollapseCore

theorem IndepPolyCollapseCore.t34_t35_t36_tail_failures :
    coeffAt (polyTkm 3 4) 15 = 1 ∧
    coeffAt (polyTkm 3 4) 14 = 60 ∧
    coeffAt (polyTkm 3 4) 13 = 5410 ∧
    isLogConcave (polyTkm 3 4) = false ∧
    isLogConcave (polyTkm 3 5) = false ∧
    isLogConcave (polyTkm 3 6) = false ∧
    isLogConcave (polyTkm 4 4) = false ∧
    isLogConcave (polyTkm 5 4) = false := by sorry
