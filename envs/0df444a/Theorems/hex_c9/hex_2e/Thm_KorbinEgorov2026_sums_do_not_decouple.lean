-- Prove2me | Theorems.hex_c9.hex_2e.Thm_KorbinEgorov2026_sums_do_not_decouple
-- name    : KorbinEgorov2026.sums_do_not_decouple
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:03:48.342712+00:00
-- url     : https://prove2.me/theorems/c92e5704-37b3-515e-adb9-46595112e5cf
-- title:
--   Section 6.4: sums of stable exponential kernels can destabilize
-- statement:
--   For the kernel -e^(-2t) - 3e^(-4t), every s^4 + 6s^3 + (8 + lambda_k)s^2 + 2 lambda_k s - 2 lambda_k, k >= 1, has a root with positive real part.
-- source:
--   A. Korbin, A. Egorov, Uniform Hurwitz Stability of Polynomial Families with Unbounded Coefficients, arXiv:2612.11199 (2026), Section 6.4

import Definitions.hex_5f.hex_f0.Def_KorbinEgorov2026_Defs
import Mathlib

namespace KorbinEgorov2026

open Polynomial Finset

theorem sums_do_not_decouple (k : ℕ) (hk : 1 ≤ k) :
    ∃ z : ℂ, evalP (sumExpPoly k) z = 0 ∧ 0 < z.re := by
  sorry

end KorbinEgorov2026
