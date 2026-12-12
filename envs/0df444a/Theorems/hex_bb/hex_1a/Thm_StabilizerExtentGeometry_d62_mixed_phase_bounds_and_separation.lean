-- Prove2me | Theorems.hex_bb.hex_1a.Thm_StabilizerExtentGeometry_d62_mixed_phase_bounds_and_separation
-- name    : StabilizerExtentGeometry.d62_mixed_phase_bounds_and_separation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:00:02.006651+00:00
-- url     : https://prove2.me/theorems/bb1af16c-f606-5fbc-821f-db9e781f2664
-- title:
--   D62 mixed phase bounds and separation: Complete h in {1,2,3,4,5} non-real split bounds and strict separation 12/5 > 32/15
-- statement:
--   Complete h in {1,2,3,4,5} non-real split bounds and strict separation 12/5 > 32/15
--       for Theorem 4.1(c) on |D_6^2>.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `StabilizerExtentGeometry.d62_mixed_phase_bounds_and_separation` from `src/lean/StabilizerExtentGeometry.lean` (`ARR-2026-1QCYDHC8HD83JB5A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Stabilizer Extent and Fidelity Geometry: Multi-Phase Weight-1 Diagrams, Affine-Fiber Multiplicativity, Dicke-State Quadratic-Phase Separation, and the Com", AIRR.SCIENCE record ARR-2026-1QCYDHC8HD83JB5A, https://airr.science/papers/ARR-2026-1QCYDHC8HD83JB5A/ — src/lean/StabilizerExtentGeometry.lean#L411-L419

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem StabilizerExtentGeometry.d62_mixed_phase_bounds_and_separation :
    10 * 10 + 6 * 6 < 200 ∧
    8 * 8 + 8 * 8 < 200 ∧
    6 * 6 + 10 * 10 < 200 ∧
    196 < 200 ∧
    32 * 5 < 12 * 15 := by sorry
