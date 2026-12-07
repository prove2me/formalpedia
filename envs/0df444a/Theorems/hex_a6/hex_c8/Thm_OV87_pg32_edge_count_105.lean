-- Prove2me | Theorems.hex_a6.hex_c8.Thm_OV87_pg32_edge_count_105
-- name    : OV87.pg32_edge_count_105
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:25:56.059043+00:00
-- url     : https://prove2.me/theorems/a6c83106-c7bd-5407-bbac-51a3297ccbba
-- title:
--   Exact Edge Count $|E(I(\mathrm{PG}(3,2)))| = 105$
-- statement:
--   The total number of point–hyperplane incidence edges in $I(\mathrm{PG}(3,2))$ is $15 \times 7 = 105$.\n\n**Formalization Note** Exact kernel evaluation (`ARR-2026-4HYGPESHWV8R8BX4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Attaining the Universal 2Delta-1 Bondage Bound at Delta=7 via PG(3,2), All-Dimension Projective Dichotomies, Global Minimum Order n=14, and All-v>=17 Cubic Rigidity", AIRR.SCIENCE record ARR-2026-4HYGPESHWV8R8BX4 (v1), https://airr.science/papers/ARR-2026-4HYGPESHWV8R8BX4/ — lean/OV87PG32BondageAndGlobalMinOrder.lean#L75-L77

import Definitions.hex_dd.hex_68.Def_OV87

open OV87

theorem OV87.pg32_edge_count_105 :
    ((List.range 15).map (fun i => popcount15 (incMask i))).foldl (· + ·) 0 = 105 := by sorry
