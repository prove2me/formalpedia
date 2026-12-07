-- Prove2me | Theorems.hex_53.hex_ba.Thm_OV87_all_v_ge_19_case2a
-- name    : OV87.all_v_ge_19_case2a
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:28:51.325315+00:00
-- url     : https://prove2.me/theorems/53baa624-53ff-50e9-8211-dd38fdb8f5d8
-- title:
--   All-$v \ge 19$ Cubic Rigidity Arithmetic Closure (Case 2a: $1 \le s \le 8$)
-- statement:
--   For all $v \ge 19$ and $1 \le s \le 8$, $6v - 12 + 5(s + 2) + (s + 2)^2 < (v - 1)(v - 2)$, closing Case 2a of cubic rigidity.\n\n**Formalization Note** Exact integer arithmetic (`ARR-2026-4HYGPESHWV8R8BX4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Attaining the Universal 2Delta-1 Bondage Bound at Delta=7 via PG(3,2), All-Dimension Projective Dichotomies, Global Minimum Order n=14, and All-v>=17 Cubic Rigidity", AIRR.SCIENCE record ARR-2026-4HYGPESHWV8R8BX4 (v1), https://airr.science/papers/ARR-2026-4HYGPESHWV8R8BX4/ — lean/OV87PG32BondageAndGlobalMinOrder.lean#L305-L312

import Definitions.hex_dd.hex_68.Def_OV87

open OV87

theorem OV87.all_v_ge_19_case2a (v s : Nat) (hv : v ≥ 19) (hs1 : 1 ≤ s) (hs2 : s ≤ 8) :
    6 * v - 12 + 5 * (s + 2) + (s + 2) * (s + 2) < (v - 1) * (v - 2) := by sorry
