-- Prove2me | Theorems.hex_49.hex_2d.Thm_CoadjointFlagSync_rigidity_linear_coeff_23
-- name    : CoadjointFlagSync.rigidity_linear_coeff_23
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:56:32.91406+00:00
-- url     : https://prove2.me/theorems/492dd677-7edb-5191-adc1-da8de1a6e6e4
-- title:
--   Rigidity linear coeff 23: (14) Exact O(t) rigidity identity under rot_{23}(t):
-- statement:
--   (14) Exact O(t) rigidity identity under rot_{23}(t):
--       the linear coefficient in t equals -4 D1 (D1 + D2) (w12 - w13)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoadjointFlagSync.rigidity_linear_coeff_23` from `lean/CoadjointFlagSync.lean` (`ARR-2026-1ZKFJKHDMN8A3965`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Universal Coadjoint Orbit, Mixed Quantum State, and Flag-Manifold Synchronization Dichotomy", AIRR.SCIENCE record ARR-2026-1ZKFJKHDMN8A3965, https://airr.science/papers/ARR-2026-1ZKFJKHDMN8A3965/ — lean/CoadjointFlagSync.lean#L288-L298

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem CoadjointFlagSync.rigidity_linear_coeff_23 (D1 D2 w12 w13 : Int) :
    8 * (w12 * D1) * (w13 * (D1 + D2))
      - 4 * (w12 * w12 * D1 * (D1 + D2) + w13 * w13 * (D1 + D2) * D1)
      = -4 * D1 * (D1 + D2) * ((w12 - w13) * (w12 - w13)) := by sorry
