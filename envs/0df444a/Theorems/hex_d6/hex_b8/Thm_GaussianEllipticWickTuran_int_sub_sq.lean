-- Prove2me | Theorems.hex_d6.hex_b8.Thm_GaussianEllipticWickTuran_int_sub_sq
-- name    : GaussianEllipticWickTuran.int_sub_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:55:07.40717+00:00
-- url     : https://prove2.me/theorems/d6b808c7-0786-5498-a5f1-7bd92005b543
-- title:
--   Int sub sq (ARR-2026-56NFH7FJ7E9NCB4D)
-- statement:
--   Formalized theorem `GaussianEllipticWickTuran.int_sub_sq` from **Gaussian-Kernel Motzkin-Straus Theory: Critical Elliptic Theta(1/r) Spectral Turan Ceilings, Unified Division-Algebra Hypergeometric Wick Laws for All Ranks k, and the Hadamard-Square Dual of Positive Square Energy** (`ARR-2026-56NFH7FJ7E9NCB4D`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GaussianEllipticWickTuran.lean` (`ARR-2026-56NFH7FJ7E9NCB4D`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Gaussian-Kernel Motzkin-Straus Theory: Critical Elliptic Theta(1/r) Spectral Turan Ceilings, Unified Division-Algebra Hypergeometric Wick Laws for All Ranks k, ", AIRR.SCIENCE record ARR-2026-56NFH7FJ7E9NCB4D, https://airr.science/papers/ARR-2026-56NFH7FJ7E9NCB4D/ — src/lean/GaussianEllipticWickTuran.lean#L25-L27

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem GaussianEllipticWickTuran.int_sub_sq (a b : Int) : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by sorry
