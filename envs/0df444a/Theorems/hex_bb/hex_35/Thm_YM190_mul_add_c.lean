-- Prove2me | Theorems.hex_bb.hex_35.Thm_YM190_mul_add_c
-- name    : YM190.mul_add_c
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:44:58.097701+00:00
-- url     : https://prove2.me/theorems/bb35f49b-75f8-5126-b5c3-6b3342382468
-- title:
--   Mul add c (ARR-2026-1BSFPHXQTD9BBRYK)
-- statement:
--   Formalized theorem `YM190.mul_add_c` from **Exact Dobrushin Conservation-Cancellation Law and Universal All-SU(N) Vertex-Star W_v16 Block-Size Optimality Peak on Four-Dimensional D_4 Lattice Yang-Mills Theory** (`ARR-2026-1BSFPHXQTD9BBRYK`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-1BSFPHXQTD9BBRYK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Dobrushin Conservation-Cancellation Law and Universal All-SU(N) Vertex-Star W_v16 Block-Size Optimality Peak on Four-Dimensional D_4 Lattice Yang-Mills Th", AIRR.SCIENCE record ARR-2026-1BSFPHXQTD9BBRYK, https://airr.science/papers/ARR-2026-1BSFPHXQTD9BBRYK/ — src/lean/Core.lean#L62-L67

theorem YM190.mul_add_c (a b c : Nat) : a * (b + c) = a * b + a * c := by sorry
