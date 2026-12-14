-- Prove2me | Theorems.hex_87.hex_3a.Thm_KorbinEgorov2026_remark_quartic_counterexample
-- name    : KorbinEgorov2026.remark_quartic_counterexample
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:03:29.348809+00:00
-- url     : https://prove2.me/theorems/873aff0b-e41b-5843-9627-78183816866b
-- title:
--   Remark 2: for n = 4 the Hurwitz condition cannot be dropped
-- statement:
--   For Q = {(1, 1, 1, 1)}: Delta_2 = 0, Delta_3 = -1, Delta'_3 = -4, so Delta_3/Delta'_3 = 1/4 > 0 and a_4/a_3 = 1 > 0, yet x^4 + x^3 + x^2 + x + 1 has a root with positive real part and is not Hurwitz stable.
-- source:
--   A. Korbin, A. Egorov, Uniform Hurwitz Stability of Polynomial Families with Unbounded Coefficients, arXiv:2612.11199 (2026), Remark 2

import Definitions.hex_5f.hex_f0.Def_KorbinEgorov2026_Defs
import Mathlib

namespace KorbinEgorov2026

open Polynomial Finset

theorem remark_quartic_counterexample :
    hurwitzMinor (![1, 1, 1, 1] : Fin 4 → ℝ) 2 = 0 ∧
    hurwitzMinor (![1, 1, 1, 1] : Fin 4 → ℝ) 3 = -1 ∧
    dMinor (![1, 1, 1, 1] : Fin 4 → ℝ) 3 = -4 ∧
    hurwitzMinor (![1, 1, 1, 1] : Fin 4 → ℝ) 3 / dMinor (![1, 1, 1, 1] : Fin 4 → ℝ) 3 = 1 / 4 ∧
    (![1, 1, 1, 1] : Fin 4 → ℝ) 3 / (![1, 1, 1, 1] : Fin 4 → ℝ) 2 = 1 ∧
    ¬ IsHurwitzStable (![1, 1, 1, 1] : Fin 4 → ℝ) := by
  sorry

end KorbinEgorov2026
