-- Prove2me | Theorems.hex_9f.hex_54.Thm_StabilizerExtentGeometry_strange_G_scale_k_minus_2
-- name    : StabilizerExtentGeometry.strange_G_scale_k_minus_2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:01:33.606464+00:00
-- url     : https://prove2.me/theorems/9f54bb6a-7661-5775-8f84-d77004e367b3
-- title:
--   Strange G scale k minus 2: Inductive Scaling Law 2 (Cases 2a, 2b, 2c of Theorem 5.1):
-- statement:
--   Inductive Scaling Law 2 (Cases 2a, 2b, 2c of Theorem 5.1):
--       g(n-1, k-2) = g(n, k), cleared by 6^n as 6 * G(n-1, k-2) = G(n, k),
--       for ALL n >= 1 and ALL 2 <= k <= 2*n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `StabilizerExtentGeometry.strange_G_scale_k_minus_2` from `src/lean/StabilizerExtentGeometry.lean` (`ARR-2026-1QCYDHC8HD83JB5A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Stabilizer Extent and Fidelity Geometry: Multi-Phase Weight-1 Diagrams, Affine-Fiber Multiplicativity, Dicke-State Quadratic-Phase Separation, and the Com", AIRR.SCIENCE record ARR-2026-1QCYDHC8HD83JB5A, https://airr.science/papers/ARR-2026-1QCYDHC8HD83JB5A/ — src/lean/StabilizerExtentGeometry.lean#L448-L473

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem StabilizerExtentGeometry.strange_G_scale_k_minus_2 (n k : Nat) (hn : 1 ≤ n) (hk1 : 2 ≤ k) (hk2 : k ≤ 2 * n) :
    6 * G_strange (n - 1) (k - 2) = G_strange n k := by sorry
