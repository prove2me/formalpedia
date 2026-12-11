-- Prove2me | Theorems.hex_9e.hex_da.Thm_CoadjointFlagSync_kahler_polar_zero_iff
-- name    : CoadjointFlagSync.kahler_polar_zero_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:54:37.447727+00:00
-- url     : https://prove2.me/theorems/9eda2c94-992b-53d2-aa04-d39612b59d53
-- title:
--   Kahler polar zero iff: (4) Vanishing characterization of the polar sum for nonnegative spectral overlaps
-- statement:
--   (4) Vanishing characterization of the polar sum for nonnegative spectral overlaps.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoadjointFlagSync.kahler_polar_zero_iff` from `lean/CoadjointFlagSync.lean` (`ARR-2026-1ZKFJKHDMN8A3965`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Universal Coadjoint Orbit, Mixed Quantum State, and Flag-Manifold Synchronization Dichotomy", AIRR.SCIENCE record ARR-2026-1ZKFJKHDMN8A3965, https://airr.science/papers/ARR-2026-1ZKFJKHDMN8A3965/ — lean/CoadjointFlagSync.lean#L107-L117

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem CoadjointFlagSync.kahler_polar_zero_iff (ap1 am1 ap2 am2 : Int)
    (h1 : 0 ≤ ap1) (h2 : 0 ≤ am1) (h3 : 0 ≤ ap2) (h4 : 0 ≤ am2) :
    4 * (ap1 * am2 + am1 * ap2) = 0 ↔ ap1 * am2 = 0 ∧ am1 * ap2 = 0 := by sorry
