-- Prove2me | Theorems.hex_c4.hex_58.Thm_QuadraturePeanoGrussEuler_disc_trap_upper_alg
-- name    : QuadraturePeanoGrussEuler.disc_trap_upper_alg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:17:03.756832+00:00
-- url     : https://prove2.me/theorems/c4581098-3d62-5ec3-9c83-7bbdc49344a8
-- title:
--   Disc trap upper alg (ARR-2026-24GF4JK3S59Z99G8)
-- statement:
--   Formalized theorem `QuadraturePeanoGrussEuler.disc_trap_upper_alg` from **Exact Quadrature, Peano-Kernel, and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry: Six-Threshold Ostrowski-Bullen-Simpson Families, Bernstein-Certified Newton-Cotes and Hermite-Simpson Kernels, Sharp Even/Odd Discrete Popoviciu-Gruss Laws, Opposite-Sign Euler-Maclaurin Bernoulli Brackets, and Weighted Fejer-Bullen Refinement Chains** (`ARR-2026-24GF4JK3S59Z99G8`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuadraturePeanoGrussEuler.lean` (`ARR-2026-24GF4JK3S59Z99G8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quadrature, Peano-Kernel, and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry: Six-Threshold Ostrowski-Bullen-Simpson Families, Bernstein-Certified Newto", AIRR.SCIENCE record ARR-2026-24GF4JK3S59Z99G8, https://airr.science/papers/ARR-2026-24GF4JK3S59Z99G8/ — src/lean/QuadraturePeanoGrussEuler.lean#L1190-L1200

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8

open QuadraturePeanoGrussEuler

theorem QuadraturePeanoGrussEuler.disc_trap_upper_alg (n S f0 fn f2n s1 s2 : Int)
    (hlin : 2 * S = (n - 1) * (n - 1 + 1))
    (hup : n * (s1 + s2) ≤ (n * (n - 1) - S) * f0 + n * (n - 1) * fn + S * f2n) :
    n * (f0 + 2 * s1 + 2 * fn + 2 * s2 + f2n) ≤ n * (n * (f0 + 2 * fn + f2n)) := by sorry
