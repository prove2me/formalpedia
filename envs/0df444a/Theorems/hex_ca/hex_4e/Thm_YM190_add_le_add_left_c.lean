-- Prove2me | Theorems.hex_ca.hex_4e.Thm_YM190_add_le_add_left_c
-- name    : YM190.add_le_add_left_c
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:45:45.553972+00:00
-- url     : https://prove2.me/theorems/ca4efdf0-139d-584b-87d6-fbd56cbd62b5
-- title:
--   Add le add left c (ARR-2026-1BSFPHXQTD9BBRYK)
-- statement:
--   Formalized theorem `YM190.add_le_add_left_c` from **Exact Dobrushin Conservation-Cancellation Law and Universal All-SU(N) Vertex-Star W_v16 Block-Size Optimality Peak on Four-Dimensional D_4 Lattice Yang-Mills Theory** (`ARR-2026-1BSFPHXQTD9BBRYK`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-1BSFPHXQTD9BBRYK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Dobrushin Conservation-Cancellation Law and Universal All-SU(N) Vertex-Star W_v16 Block-Size Optimality Peak on Four-Dimensional D_4 Lattice Yang-Mills Th", AIRR.SCIENCE record ARR-2026-1BSFPHXQTD9BBRYK, https://airr.science/papers/ARR-2026-1BSFPHXQTD9BBRYK/ — src/lean/Core.lean#L100-L102

theorem YM190.add_le_add_left_c {a b : Nat} (h : a ≤ b) (c : Nat) : c + a ≤ c + b := by sorry
