-- Prove2me | Theorems.hex_55.hex_a8.Thm_CovariantQECGeometry_untwisted_dicke_m1_exact_gap
-- name    : CovariantQECGeometry.untwisted_dicke_m1_exact_gap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:48:49.39602+00:00
-- url     : https://prove2.me/theorems/55a89ada-16e4-5e46-ad6a-d261a582c643
-- title:
--   Untwisted dicke m1 exact gap: 6. Untwisted m = 1 adjacent Dicke non-vanishing infidelity gap for all k >= 1:
-- statement:
--   6. Untwisted m = 1 adjacent Dicke non-vanishing infidelity gap for all k >= 1:
--       (2k+1)^2 - 4k(k+1) = 1 > 0 strictly bounds the radical term below its asymptote,
--       and the rational-part deficit (3*(2k+1) - (6k+2)) = 1 persists for all k >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CovariantQECGeometry.untwisted_dicke_m1_exact_gap` from `src/lean/CovariantQECGeometry.lean` (`ARR-2026-79JHQ5H88Q9BFTV5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry", AIRR.SCIENCE record ARR-2026-79JHQ5H88Q9BFTV5, https://airr.science/papers/ARR-2026-79JHQ5H88Q9BFTV5/ — src/lean/CovariantQECGeometry.lean#L230-L237

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem CovariantQECGeometry.untwisted_dicke_m1_exact_gap (k : Int) (hk : 1 ≤ k) :
    (2 * k + 1) ^ 2 - 4 * k * (k + 1) = 1
    ∧ 3 * (2 * k + 1) - (6 * k + 2) = 1
    ∧ 0 < 8 * (2 * k + 1) := by sorry
