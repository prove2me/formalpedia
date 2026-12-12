-- Prove2me | Theorems.hex_5a.hex_d2.Thm_StabilizerExtentGeometry_dicke_nonbipartite_k6_max
-- name    : StabilizerExtentGeometry.dicke_nonbipartite_k6_max
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:01:08.798131+00:00
-- url     : https://prove2.me/theorems/5ad28d76-c47c-5813-98a3-076e6cca1460
-- title:
--   Dicke nonbipartite k6 max: Non-bipartite complete-graph maximization for Theorem 4.1(b):
-- statement:
--   Non-bipartite complete-graph maximization for Theorem 4.1(b):
--       For every v >= 3, 8 * (v * (v - 1))^2 <= 225 * 2^(v - 1),
--       with unique global maximum at K_6 (v = 6, giving 225/32).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `StabilizerExtentGeometry.dicke_nonbipartite_k6_max` from `src/lean/StabilizerExtentGeometry.lean` (`ARR-2026-1QCYDHC8HD83JB5A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Stabilizer Extent and Fidelity Geometry: Multi-Phase Weight-1 Diagrams, Affine-Fiber Multiplicativity, Dicke-State Quadratic-Phase Separation, and the Com", AIRR.SCIENCE record ARR-2026-1QCYDHC8HD83JB5A, https://airr.science/papers/ARR-2026-1QCYDHC8HD83JB5A/ — src/lean/StabilizerExtentGeometry.lean#L239-L271

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem StabilizerExtentGeometry.dicke_nonbipartite_k6_max :
    ∀ v : Nat, 3 ≤ v → 8 * (v * (v - 1)) * (v * (v - 1)) ≤ 225 * 2 ^ (v - 1) := by sorry
