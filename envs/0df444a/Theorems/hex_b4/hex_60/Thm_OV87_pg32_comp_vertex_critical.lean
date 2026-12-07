-- Prove2me | Theorems.hex_b4.hex_60.Thm_OV87_pg32_comp_vertex_critical
-- name    : OV87.pg32_comp_vertex_critical
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:27:19.845613+00:00
-- url     : https://prove2.me/theorems/b460d033-5382-5ce5-b632-ec0509113cc4
-- title:
--   6-Vertex-Criticality of $\overline{I}(\mathrm{PG}(3,2))$
-- statement:
--   Removing a vertex from $\overline{I}(\mathrm{PG}(3,2))$ admits an explicit 5-vertex dominating set, confirming 6-vertex-criticality at $d = 3$.\n\n**Formalization Note** Explicit bitmask witness (`ARR-2026-4HYGPESHWV8R8BX4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Attaining the Universal 2Delta-1 Bondage Bound at Delta=7 via PG(3,2), All-Dimension Projective Dichotomies, Global Minimum Order n=14, and All-v>=17 Cubic Rigidity", AIRR.SCIENCE record ARR-2026-4HYGPESHWV8R8BX4 (v1), https://airr.science/papers/ARR-2026-4HYGPESHWV8R8BX4/ — lean/OV87PG32BondageAndGlobalMinOrder.lean#L224-L227

import Definitions.hex_dd.hex_68.Def_OV87

open OV87

theorem OV87.pg32_comp_vertex_critical :
    ((coverMask compMask [1, 2] ||| maskBit [3, 7, 11]) == full15) = true ∧
    (((coverMask compMask [3, 7, 11] ||| maskBit [1, 2]) &&& full15Minus0) == full15Minus0) = true := by sorry
