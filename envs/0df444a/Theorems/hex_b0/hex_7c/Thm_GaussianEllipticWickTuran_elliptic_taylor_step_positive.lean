-- Prove2me | Theorems.hex_b0.hex_7c.Thm_GaussianEllipticWickTuran_elliptic_taylor_step_positive
-- name    : GaussianEllipticWickTuran.elliptic_taylor_step_positive
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:55:51.603742+00:00
-- url     : https://prove2.me/theorems/b07c3f9b-9fcd-58b7-9838-a1ab5d01ab70
-- title:
--   Elliptic taylor step positive: Strict positivity of every Taylor coefficient ((2n-1)!!/(2n)!!)^2 / (n+1) > 0:
-- statement:
--   Strict positivity of every Taylor coefficient ((2n-1)!!/(2n)!!)^2 / (n+1) > 0:
--       inductive factor (2n+1)^2 > 0 and (2n+2)^2 > 0 for every n : Nat.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GaussianEllipticWickTuran.elliptic_taylor_step_positive` from `src/lean/GaussianEllipticWickTuran.lean` (`ARR-2026-56NFH7FJ7E9NCB4D`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Gaussian-Kernel Motzkin-Straus Theory: Critical Elliptic Theta(1/r) Spectral Turan Ceilings, Unified Division-Algebra Hypergeometric Wick Laws for All Ranks k, ", AIRR.SCIENCE record ARR-2026-56NFH7FJ7E9NCB4D, https://airr.science/papers/ARR-2026-56NFH7FJ7E9NCB4D/ — src/lean/GaussianEllipticWickTuran.lean#L119-L125

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem GaussianEllipticWickTuran.elliptic_taylor_step_positive (n : Nat) :
    0 < (2 * n + 1) * (2 * n + 1) ∧ 0 < (2 * n + 2) * (2 * n + 2) := by sorry
