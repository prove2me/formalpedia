-- Prove2me | Theorems.hex_4f.hex_0f.Thm_DistanceThreeEigSwitching_quad_strict_ge_five
-- name    : DistanceThreeEigSwitching.quad_strict_ge_five
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:22:29.751534+00:00
-- url     : https://prove2.me/theorems/4f0f749b-d768-5960-9001-7dac8a6f199c
-- title:
--   Quad strict ge five: Helper quadratic inequality: for all `t ≥ 5`, `6 * (t - 2) * (t - 2) > 2 * t * (t - 1)`
-- statement:
--   Helper quadratic inequality: for all `t ≥ 5`, `6 * (t - 2) * (t - 2) > 2 * t * (t - 1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceThreeEigSwitching.quad_strict_ge_five` from `src/lean/DistanceThreeEigSwitchingCore.lean` (`ARR-2026-50GYXTNMTH87HTDY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cartesian Ratio-Matching Closure, Kernel-Projection Obstructions, and E_r-Equitable Complex Seidel-Switching Families for Distance Spectrum {rho, 0, -c}", AIRR.SCIENCE record ARR-2026-50GYXTNMTH87HTDY, https://airr.science/papers/ARR-2026-50GYXTNMTH87HTDY/ â€” src/lean/DistanceThreeEigSwitchingCore.lean#L160-L179

import Definitions.hex_76.hex_0b.Def_DistanceThreeEigSwitchingCore_87HTDY

open DistanceThreeEigSwitching

theorem DistanceThreeEigSwitching.quad_strict_ge_five (t : Nat) (ht : t ≥ 5) :
    6 * (t - 2) * (t - 2) > 2 * t * (t - 1) := by sorry
