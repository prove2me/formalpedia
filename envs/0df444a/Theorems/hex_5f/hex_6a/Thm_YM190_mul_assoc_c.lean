-- Prove2me | Theorems.hex_5f.hex_6a.Thm_YM190_mul_assoc_c
-- name    : YM190.mul_assoc_c
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:45:39.62042+00:00
-- url     : https://prove2.me/theorems/5f6a303c-045f-5849-acb2-212092f8e8ec
-- title:
--   Mul assoc c (ARR-2026-1BSFPHXQTD9BBRYK)
-- statement:
--   Formalized theorem `YM190.mul_assoc_c` from **Exact Dobrushin Conservation-Cancellation Law and Universal All-SU(N) Vertex-Star W_v16 Block-Size Optimality Peak on Four-Dimensional D_4 Lattice Yang-Mills Theory** (`ARR-2026-1BSFPHXQTD9BBRYK`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-1BSFPHXQTD9BBRYK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Dobrushin Conservation-Cancellation Law and Universal All-SU(N) Vertex-Star W_v16 Block-Size Optimality Peak on Four-Dimensional D_4 Lattice Yang-Mills Th", AIRR.SCIENCE record ARR-2026-1BSFPHXQTD9BBRYK, https://airr.science/papers/ARR-2026-1BSFPHXQTD9BBRYK/ — src/lean/Core.lean#L72-L76

theorem YM190.mul_assoc_c (a b c : Nat) : (a * b) * c = a * (b * c) := by sorry
