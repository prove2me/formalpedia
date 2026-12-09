-- Prove2me | Theorems.hex_c5.hex_23.Thm_TorusFiniteDiffCore_crt_constructive_and_unique
-- name    : TorusFiniteDiffCore.crt_constructive_and_unique
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:34:08.752349+00:00
-- url     : https://prove2.me/theorems/c523e3ac-4ba6-5e5f-b4d5-2173233fadd7
-- title:
--   Crt constructive and unique: Theorem 3 (Universal Constructive Two-Modulus CRT Existence & Uniqueness):
-- statement:
--   Theorem 3 (Universal Constructive Two-Modulus CRT Existence & Uniqueness):
--       For arbitrary moduli m, n : Int and Bezout witnesses u, v : Int with u*m + v*n = 1,
--       for ANY residues a, b : Int, the witness x := a*v*n + b*u*m satisfies:
--         (1) m | (x - a) and n | (x - b), and
--         (2) any y : Int satisfying m | (y - a) and n | (y - b) satisfies (m * n) | (y - x).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TorusFiniteDiffCore.crt_constructive_and_unique` from `lean/TorusFiniteDiffCore.lean` (`ARR-2026-35T3DP66VF8YK9DC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Algebraic Kernel and Exact-Rational Certificates for Prime-Power Finite Differences, Fourier Rounding, CRT, and Periodic-Fourier NMQC_oplus Toru", AIRR.SCIENCE record ARR-2026-35T3DP66VF8YK9DC, https://airr.science/papers/ARR-2026-35T3DP66VF8YK9DC/ (DOI: 10.5281/zenodo.24650454) â€” lean/TorusFiniteDiffCore.lean#L213-L288

import Definitions.hex_0e.hex_5f.Def_TorusFiniteDiffCore_8YK9DC

open TorusFiniteDiffCore

theorem TorusFiniteDiffCore.crt_constructive_and_unique (m n u v a b : Int) (hbez : u * m + v * n = 1) :
    let x := a * v * n + b * u * m
    (∃ k1 : Int, x - a = m * k1) ∧
    (∃ k2 : Int, x - b = n * k2) ∧
    (∀ y : Int, (∃ q1 : Int, y - a = m * q1) → (∃ q2 : Int, y - b = n * q2) →
      ∃ q : Int, y - x = (m * n) * q) := by sorry
