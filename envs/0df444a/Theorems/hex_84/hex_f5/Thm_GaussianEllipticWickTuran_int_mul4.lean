-- Prove2me | Theorems.hex_84.hex_f5.Thm_GaussianEllipticWickTuran_int_mul4
-- name    : GaussianEllipticWickTuran.int_mul4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:55:17.522543+00:00
-- url     : https://prove2.me/theorems/84f5de26-47b4-595f-bcfe-5857b595dde8
-- title:
--   Int mul4 (ARR-2026-56NFH7FJ7E9NCB4D)
-- statement:
--   Formalized theorem `GaussianEllipticWickTuran.int_mul4` from **Gaussian-Kernel Motzkin-Straus Theory: Critical Elliptic Theta(1/r) Spectral Turan Ceilings, Unified Division-Algebra Hypergeometric Wick Laws for All Ranks k, and the Hadamard-Square Dual of Positive Square Energy** (`ARR-2026-56NFH7FJ7E9NCB4D`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GaussianEllipticWickTuran.lean` (`ARR-2026-56NFH7FJ7E9NCB4D`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Gaussian-Kernel Motzkin-Straus Theory: Critical Elliptic Theta(1/r) Spectral Turan Ceilings, Unified Division-Algebra Hypergeometric Wick Laws for All Ranks k, ", AIRR.SCIENCE record ARR-2026-56NFH7FJ7E9NCB4D, https://airr.science/papers/ARR-2026-56NFH7FJ7E9NCB4D/ — src/lean/GaussianEllipticWickTuran.lean#L29-L30

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem GaussianEllipticWickTuran.int_mul4 (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by sorry
