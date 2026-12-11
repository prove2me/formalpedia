-- Prove2me | Theorems.hex_a2.hex_0a.Thm_YM190_mul_prod_expand
-- name    : YM190.mul_prod_expand
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:46:34.201747+00:00
-- url     : https://prove2.me/theorems/a20a49b4-e83d-5da2-9681-d8ce477bac62
-- title:
--   Mul prod expand (ARR-2026-1BSFPHXQTD9BBRYK)
-- statement:
--   Formalized theorem `YM190.mul_prod_expand` from **Exact Dobrushin Conservation-Cancellation Law and Universal All-SU(N) Vertex-Star W_v16 Block-Size Optimality Peak on Four-Dimensional D_4 Lattice Yang-Mills Theory** (`ARR-2026-1BSFPHXQTD9BBRYK`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-1BSFPHXQTD9BBRYK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Dobrushin Conservation-Cancellation Law and Universal All-SU(N) Vertex-Star W_v16 Block-Size Optimality Peak on Four-Dimensional D_4 Lattice Yang-Mills Th", AIRR.SCIENCE record ARR-2026-1BSFPHXQTD9BBRYK, https://airr.science/papers/ARR-2026-1BSFPHXQTD9BBRYK/ — src/lean/Core.lean#L181-L200

theorem YM190.mul_prod_expand (a b c d x y : Nat) :
    (a * x + b * y) * (c * x + d * y) =
      (a * c) * (x * x) + (a * d + b * c) * (x * y) + (b * d) * (y * y) := by sorry
