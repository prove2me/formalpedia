-- Prove2me | Theorems.hex_c3.hex_e1.Thm_QuadraturePeanoGrussEuler_sumPairs_nonneg
-- name    : QuadraturePeanoGrussEuler.sumPairs_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:17:15.518911+00:00
-- url     : https://prove2.me/theorems/c3e1d3f8-3226-5ca6-8e2b-2826660e5197
-- title:
--   Sum Pairs nonneg (ARR-2026-24GF4JK3S59Z99G8)
-- statement:
--   Formalized theorem `QuadraturePeanoGrussEuler.sumPairs_nonneg` from **Exact Quadrature, Peano-Kernel, and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry: Six-Threshold Ostrowski-Bullen-Simpson Families, Bernstein-Certified Newton-Cotes and Hermite-Simpson Kernels, Sharp Even/Odd Discrete Popoviciu-Gruss Laws, Opposite-Sign Euler-Maclaurin Bernoulli Brackets, and Weighted Fejer-Bullen Refinement Chains** (`ARR-2026-24GF4JK3S59Z99G8`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuadraturePeanoGrussEuler.lean` (`ARR-2026-24GF4JK3S59Z99G8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quadrature, Peano-Kernel, and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry: Six-Threshold Ostrowski-Bullen-Simpson Families, Bernstein-Certified Newto", AIRR.SCIENCE record ARR-2026-24GF4JK3S59Z99G8, https://airr.science/papers/ARR-2026-24GF4JK3S59Z99G8/ — src/lean/QuadraturePeanoGrussEuler.lean#L82-L91

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8

open QuadraturePeanoGrussEuler

theorem QuadraturePeanoGrussEuler.sumPairs_nonneg {g : Nat → Nat → Int}
    (hg : ∀ i j, 1 ≤ i → i < j → 0 ≤ g i j) : ∀ n : Nat, 0 ≤ sumPairs g n := by sorry
