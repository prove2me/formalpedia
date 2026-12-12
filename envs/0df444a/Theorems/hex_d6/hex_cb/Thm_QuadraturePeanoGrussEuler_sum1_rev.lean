-- Prove2me | Theorems.hex_d6.hex_cb.Thm_QuadraturePeanoGrussEuler_sum1_rev
-- name    : QuadraturePeanoGrussEuler.sum1_rev
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:16:51.922862+00:00
-- url     : https://prove2.me/theorems/d6cb04a2-1852-5e66-a534-178339ace823
-- title:
--   Sum1 rev (ARR-2026-24GF4JK3S59Z99G8)
-- statement:
--   Formalized theorem `QuadraturePeanoGrussEuler.sum1_rev` from **Exact Quadrature, Peano-Kernel, and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry: Six-Threshold Ostrowski-Bullen-Simpson Families, Bernstein-Certified Newton-Cotes and Hermite-Simpson Kernels, Sharp Even/Odd Discrete Popoviciu-Gruss Laws, Opposite-Sign Euler-Maclaurin Bernoulli Brackets, and Weighted Fejer-Bullen Refinement Chains** (`ARR-2026-24GF4JK3S59Z99G8`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuadraturePeanoGrussEuler.lean` (`ARR-2026-24GF4JK3S59Z99G8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quadrature, Peano-Kernel, and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry: Six-Threshold Ostrowski-Bullen-Simpson Families, Bernstein-Certified Newto", AIRR.SCIENCE record ARR-2026-24GF4JK3S59Z99G8, https://airr.science/papers/ARR-2026-24GF4JK3S59Z99G8/ — src/lean/QuadraturePeanoGrussEuler.lean#L1160-L1184

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8

open QuadraturePeanoGrussEuler

theorem QuadraturePeanoGrussEuler.sum1_rev (g : Nat → Int) (n : Nat) :
    ∀ m : Nat, m ≤ n → sum1 (fun j => g (n - j)) m = sum1 (fun j => g (n - m + j - 1)) m := by sorry
