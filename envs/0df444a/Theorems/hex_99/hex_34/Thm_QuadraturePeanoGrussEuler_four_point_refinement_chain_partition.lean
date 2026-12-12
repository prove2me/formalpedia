-- Prove2me | Theorems.hex_99.hex_34.Thm_QuadraturePeanoGrussEuler_four_point_refinement_chain_partition
-- name    : QuadraturePeanoGrussEuler.four_point_refinement_chain_partition
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:16:25.795549+00:00
-- url     : https://prove2.me/theorems/9934743f-3c70-5a6a-926d-e19d2d07dce4
-- title:
--   Four point refinement chain partition: **Theorem 25** (`four_point_refinement_chain_partition`):
-- statement:
--   **Theorem 25** (`four_point_refinement_chain_partition`):
--       Exact rational partition of the 4-point refinement chain `M ≤ I ≤ S ≤ B ≤ T`
--       (cleared by 6: `M6 = 6M`, `I6 = 6I`, `S6 = 4M + 2T`, `B6 = 3M + 3T`, `T6 = 6T`):
--       from `M ≤ I` and `3*I ≤ 2*M + T` alone (which imply `M ≤ T`), we obtain
--       `6*M ≤ 6*I ≤ 4*M + 2*T ≤ 3*M + 3*T ≤ 6*T` with exact `1:3` partition
--       `(3*M + 3*T) - (4*M + 2*T) = T - M` and `6*T - (3*M + 3*T) = 3*(T - M)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuadraturePeanoGrussEuler.four_point_refinement_chain_partition` from `src/lean/QuadraturePeanoGrussEuler.lean` (`ARR-2026-24GF4JK3S59Z99G8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quadrature, Peano-Kernel, and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry: Six-Threshold Ostrowski-Bullen-Simpson Families, Bernstein-Certified Newto", AIRR.SCIENCE record ARR-2026-24GF4JK3S59Z99G8, https://airr.science/papers/ARR-2026-24GF4JK3S59Z99G8/ — src/lean/QuadraturePeanoGrussEuler.lean#L1039-L1054

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8

open QuadraturePeanoGrussEuler

theorem QuadraturePeanoGrussEuler.four_point_refinement_chain_partition (M I T : Int)
    (hMI : M ≤ I) (hIS : 3 * I ≤ 2 * M + T) :
    M ≤ T ∧
    6 * M ≤ 6 * I ∧
    6 * I ≤ 4 * M + 2 * T ∧
    4 * M + 2 * T ≤ 3 * M + 3 * T ∧
    3 * M + 3 * T ≤ 6 * T ∧
    (3 * M + 3 * T) - (4 * M + 2 * T) = T - M ∧
    6 * T - (3 * M + 3 * T) = 3 * (T - M) := by sorry
