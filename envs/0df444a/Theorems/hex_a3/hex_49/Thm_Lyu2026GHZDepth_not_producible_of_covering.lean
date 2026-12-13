-- Prove2me | Theorems.hex_a3.hex_49.Thm_Lyu2026GHZDepth_not_producible_of_covering
-- name    : Lyu2026GHZDepth.not_producible_of_covering
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:04:36.804372+00:00
-- url     : https://prove2.me/theorems/a34915b2-dd62-578c-b767-925546bbb31a
-- title:
--   A covering certificate detects depth > k
-- statement:
--   For k < N and a k-covering y of value Y with 2Y/(2^N + 2Y) < x, rho(x) is not k-producible.
-- source:
--   L. Lyu, Exact Entanglement Depth of Noisy GHZ States, arXiv:2612.13849 (2026), Theorem 1, only-if direction

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib

namespace Lyu2026GHZDepth

open Finset

theorem not_producible_of_covering {N k : ℕ} (hk : k < N) {y : Finset (Fin N) → ℝ}
    (hy : IsCovering N k y) {x : ℝ} (hx : 2 * covVal N y / (2 ^ N + 2 * covVal N y) < x) :
    ¬ IsKProducible k (rhoWN N x) := by
  sorry

end Lyu2026GHZDepth
