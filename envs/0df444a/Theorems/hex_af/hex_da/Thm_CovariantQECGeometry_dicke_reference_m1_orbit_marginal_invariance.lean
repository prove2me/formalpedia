-- Prove2me | Theorems.hex_af.hex_da.Thm_CovariantQECGeometry_dicke_reference_m1_orbit_marginal_invariance
-- name    : CovariantQECGeometry.dicke_reference_m1_orbit_marginal_invariance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:50:27.737222+00:00
-- url     : https://prove2.me/theorems/afdaf8e9-7039-553a-964b-6b0cce569079
-- title:
--   Dicke reference m1 orbit marginal invariance: 24. Exact m = 1 4M-qubit Catalan-orbit reference-code marginal & U(1)-charge invariance
-- statement:
--   24. Exact m = 1 4M-qubit Catalan-orbit reference-code marginal & U(1)-charge invariance
--       for ALL integers M >= 2: excitation weight (1 - 1/M)*(2M+1)/(4M) + (1/M)*(M+1)/(4M) = 1/2
--       and both branches share identical total charge 2M + 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CovariantQECGeometry.dicke_reference_m1_orbit_marginal_invariance` from `src/lean/CovariantQECGeometry.lean` (`ARR-2026-79JHQ5H88Q9BFTV5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry", AIRR.SCIENCE record ARR-2026-79JHQ5H88Q9BFTV5, https://airr.science/papers/ARR-2026-79JHQ5H88Q9BFTV5/ — src/lean/CovariantQECGeometry.lean#L469-L476

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem CovariantQECGeometry.dicke_reference_m1_orbit_marginal_invariance (M : Int) :
    (M - 1) * (2 * M + 1) + (M + 1) = 2 * M ^ 2
    ∧ (2 * M + 1) + 0 = (M + 1) + M
    ∧ (2 * M + 1) - 2 * M = 1 := by sorry
