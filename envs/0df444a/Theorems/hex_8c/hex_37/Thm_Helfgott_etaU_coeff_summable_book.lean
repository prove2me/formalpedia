-- Prove2me | Theorems.hex_8c.hex_37.Thm_Helfgott_etaU_coeff_summable_book
-- name    : Helfgott.etaU_coeff_summable_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T16:10:43.089079+00:00
-- url     : https://prove2.me/theorems/8c372d6d-e362-5b67-9226-18d45b345f11
-- title:
--   Summability of the etaU-weighted von Mangoldt coefficients
-- statement:
--   ## Summability of `Λ(n)·η(n/y)`
--
--   For every `y > 0` the sequence `n ↦ ‖Λ(n)·η(n/y)‖` (as a complex number) is summable.
--
--   Because `η(u) = η_*(u/49)` and `η_*` satisfies the Gaussian-type bound
--   `|η_*(t)| ≤ 144·49²·t²·exp(-(49²/2)t²)` together with `Λ(n) ≤ n`, the terms are dominated by
--   `C·n³·exp(-c(n/y)²)`, whose sum over `n` converges for any `y > 0`. This is the summability
--   side condition `hc` required by `norm_expTsum_le_of_chars_book`.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/Helfgott/Decay.lean`
--   `summable_etaStar` / `summable_vonMangoldt_mul` (AddCircle-free).
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/Helfgott/Decay.lean summable_etaStar

import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
open MeasureTheory FourierTransform
open scoped BigOperators Classical ArithmeticFunction.vonMangoldt

namespace Helfgott

theorem etaU_coeff_summable_book {y : ℝ} (hy : 0 < y) :
    Summable fun n : ℕ => ‖((ArithmeticFunction.vonMangoldt n * etaU (n / y) : ℝ) : ℂ)‖ := by sorry

end Helfgott
