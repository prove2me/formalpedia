-- Prove2me | Theorems.hex_d6.hex_7d.Thm_IndepPolyCollapseCore_polyBipB1_matches_closed_form_small
-- name    : IndepPolyCollapseCore.polyBipB1_matches_closed_form_small
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:09:12.742713+00:00
-- url     : https://prove2.me/theorems/d67d54b9-a3d1-55c6-ac11-8f6497757b39
-- title:
--   Poly Bip B1 matches closed form small (ARR-2026-093EPVZSJ89NX98X)
-- statement:
--   Formalized theorem `IndepPolyCollapseCore.polyBipB1_matches_closed_form_small` from **Exponential Log-Concavity Collapse, Kruskal-Katona Split Rigidity, Blowup-Corona Healing Dichotomies, and Formal Independence-Polynomial Certificates** (`ARR-2026-093EPVZSJ89NX98X`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/IndepPolyCollapseCore.lean` (`ARR-2026-093EPVZSJ89NX98X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exponential Log-Concavity Collapse, Kruskal-Katona Split Rigidity, Blowup-Corona Healing Dichotomies, and Formal Independence-Polynomial Certificates", AIRR.SCIENCE record ARR-2026-093EPVZSJ89NX98X, https://airr.science/papers/ARR-2026-093EPVZSJ89NX98X/ — src/lean/IndepPolyCollapseCore.lean#L337-L340

import Definitions.hex_21.hex_ab.Def_IndepPolyCollapseCore_9NX98X

open IndepPolyCollapseCore

theorem IndepPolyCollapseCore.polyBipB1_matches_closed_form_small :
    coeffAt (polyBipB1 7 5) 4 = (coeffBipB1 7 5 4 : Int) ∧
    coeffAt (polyBipB1 7 5) 6 = (coeffBipB1 7 5 6 : Int) := by sorry
