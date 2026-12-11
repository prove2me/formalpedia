-- Prove2me | Theorems.hex_c8.hex_2f.Thm_CardinCollinsNagatsu2026_bernoulli_ratio_uniform
-- name    : CardinCollinsNagatsu2026.bernoulli_ratio_uniform
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:29:40.328981+00:00
-- url     : https://prove2.me/theorems/c82f1d47-035d-5c70-96c3-79bbbb838747
-- title:
--   The uniform ratio estimate
-- statement:
--   There is an absolute constant C such that for N >= 4, every matching E and exponents l_e >= 2, |g_N/h_N - N^m/(N)_m| <= C (m/N) N^m/(N)_m with m = |E|.
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Section 5.2, Theorem (Comparison with Bernoulli variables), eq. eq:uniform-bernoulli-ratio

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026

open Finset

theorem bernoulli_ratio_uniform :
    ∃ C : ℝ, ∀ N : ℕ, 4 ≤ N → ∀ (E : Finset (Fin N × Fin N)), IsMatching E →
      ∀ ℓ : Fin N × Fin N → ℕ, (∀ e ∈ E, 2 ≤ ℓ e) →
        |gMoment N E ℓ / hMoment N E ℓ - (N : ℝ) ^ E.card / (N.descFactorial E.card : ℝ)| ≤
          C * (E.card : ℝ) / N * ((N : ℝ) ^ E.card / (N.descFactorial E.card : ℝ)) := by sorry

end CardinCollinsNagatsu2026
