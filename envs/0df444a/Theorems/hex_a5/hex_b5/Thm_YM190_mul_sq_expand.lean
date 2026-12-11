-- Prove2me | Theorems.hex_a5.hex_b5.Thm_YM190_mul_sq_expand
-- name    : YM190.mul_sq_expand
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:46:28.095879+00:00
-- url     : https://prove2.me/theorems/a5b5e4f5-bddc-5c6c-9a9e-d0e4f9fb440a
-- title:
--   Mul sq expand (ARR-2026-1BSFPHXQTD9BBRYK)
-- statement:
--   Formalized theorem `YM190.mul_sq_expand` from **Exact Dobrushin Conservation-Cancellation Law and Universal All-SU(N) Vertex-Star W_v16 Block-Size Optimality Peak on Four-Dimensional D_4 Lattice Yang-Mills Theory** (`ARR-2026-1BSFPHXQTD9BBRYK`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-1BSFPHXQTD9BBRYK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Dobrushin Conservation-Cancellation Law and Universal All-SU(N) Vertex-Star W_v16 Block-Size Optimality Peak on Four-Dimensional D_4 Lattice Yang-Mills Th", AIRR.SCIENCE record ARR-2026-1BSFPHXQTD9BBRYK, https://airr.science/papers/ARR-2026-1BSFPHXQTD9BBRYK/ — src/lean/Core.lean#L156-L179

theorem YM190.mul_sq_expand (a b x y : Nat) :
    (a * x + b * y) * (a * x + b * y) =
      (a * a) * (x * x) + (2 * a * b) * (x * y) + (b * b) * (y * y) := by sorry
