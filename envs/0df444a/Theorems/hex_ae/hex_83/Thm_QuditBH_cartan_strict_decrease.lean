-- Prove2me | Theorems.hex_ae.hex_83.Thm_QuditBH_cartan_strict_decrease
-- name    : QuditBH.cartan_strict_decrease
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:56:29.656955+00:00
-- url     : https://prove2.me/theorems/ae837ead-812b-5338-848e-137e379e892f
-- title:
--   Cartan strict decrease: Universal algebraic core of Cartan radius monotonicity:
-- statement:
--   Universal algebraic core of Cartan radius monotonicity:
--       for every `j >= 2`, `(j - 1)^2 * j < (j - 1) * j * (j + 1)`, proving
--       `((j - 1) / sqrt(j * (j + 1)))^2 < (j - 1) / j`, hence `s_0 = s_1 > s_2 > ... > s_{K-1}`
--       and `mu_0(K) = sqrt(K) * sum_{m=1}^{K-1} 1 / sqrt(m * (m + 1))` for ALL `K >= 2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuditBH.cartan_strict_decrease` from `src/lean/QuditBH.lean` (`ARR-2026-6Q7ZC60VX78X0BP3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust-Hille Inequalities for Qudit Systems", AIRR.SCIENCE record ARR-2026-6Q7ZC60VX78X0BP3, https://airr.science/papers/ARR-2026-6Q7ZC60VX78X0BP3/ — src/lean/QuditBH.lean#L158-L171

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem QuditBH.cartan_strict_decrease (j : Nat) (hj : 2 <= j) :
    (j - 1) * (j - 1) * j < (j - 1) * j * (j + 1) := by sorry
