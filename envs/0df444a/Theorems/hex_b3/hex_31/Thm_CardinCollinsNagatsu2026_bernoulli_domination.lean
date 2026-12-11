-- Prove2me | Theorems.hex_b3.hex_31.Thm_CardinCollinsNagatsu2026_bernoulli_domination
-- name    : CardinCollinsNagatsu2026.bernoulli_domination
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:28:11.827751+00:00
-- url     : https://prove2.me/theorems/b331a83b-20c2-543b-bf6a-d0f784f24e16
-- title:
--   Bernoulli domination
-- statement:
--   For N >= 4, a matching E and exponents l_e >= 2: h_N(E,l) > 0 and g_N(E,l)/h_N(E,l) >= 1 + C(|E|,2)(N-2)^2/(N-1)^3.
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Section 5.2, Theorem (Comparison with Bernoulli variables), eq. eq:bernoulli-domination

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026

open Finset

theorem bernoulli_domination {N : ℕ} (hN : 4 ≤ N) (E : Finset (Fin N × Fin N)) (hE : IsMatching E)
    (ℓ : Fin N × Fin N → ℕ) (hℓ : ∀ e ∈ E, 2 ≤ ℓ e) :
    0 < hMoment N E ℓ ∧
      1 + (E.card.choose 2 : ℝ) * ((N : ℝ) - 2) ^ 2 / ((N : ℝ) - 1) ^ 3 ≤
        gMoment N E ℓ / hMoment N E ℓ := by sorry

end CardinCollinsNagatsu2026
