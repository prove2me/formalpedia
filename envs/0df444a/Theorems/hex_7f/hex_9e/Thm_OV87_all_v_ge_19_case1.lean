-- Prove2me | Theorems.hex_7f.hex_9e.Thm_OV87_all_v_ge_19_case1
-- name    : OV87.all_v_ge_19_case1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:28:36.192173+00:00
-- url     : https://prove2.me/theorems/7f9efb8c-faf2-54ce-b357-246e0302156e
-- title:
--   All-$v \ge 19$ Cubic Rigidity Arithmetic Closure (Case 1: $s \ge 9$)
-- statement:
--   For all $v \ge 19$ and $9 \le s \le v - 6$, $6v + 5(v - 1) + (v - 3 - s)(v - 1) < v(v - 1)$, closing Case 1 of the $S$-pairing rigidity theorem $b(K_{v,v} \setminus E(H)) = v$.\n\n**Formalization Note** Exact integer arithmetic (`ARR-2026-4HYGPESHWV8R8BX4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Attaining the Universal 2Delta-1 Bondage Bound at Delta=7 via PG(3,2), All-Dimension Projective Dichotomies, Global Minimum Order n=14, and All-v>=17 Cubic Rigidity", AIRR.SCIENCE record ARR-2026-4HYGPESHWV8R8BX4 (v1), https://airr.science/papers/ARR-2026-4HYGPESHWV8R8BX4/ — lean/OV87PG32BondageAndGlobalMinOrder.lean#L295-L303

import Definitions.hex_dd.hex_68.Def_OV87

open OV87

theorem OV87.all_v_ge_19_case1 (v s : Nat) (hv : v ≥ 19) (hs1 : s ≥ 9) (_hs2 : s ≤ v - 6) :
    6 * v + 5 * (v - 1) + (v - 3 - s) * (v - 1) < v * (v - 1) := by sorry
