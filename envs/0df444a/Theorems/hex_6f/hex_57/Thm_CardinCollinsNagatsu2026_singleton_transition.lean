-- Prove2me | Theorems.hex_6f.hex_57.Thm_CardinCollinsNagatsu2026_singleton_transition
-- name    : CardinCollinsNagatsu2026.singleton_transition
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:29:28.370761+00:00
-- url     : https://prove2.me/theorems/6f5762bd-f22e-5aaf-a489-ddf173e4684d
-- title:
--   The singleton transition
-- statement:
--   For fixed Lambda > 0, sup over 2 <= k <= Lambda N^{1/3} of |a_k(N)/ã_k(N) - Phi_k(k^3/N)| tends to 0 as N tends to infinity, where Phi_k(u) = cosh((2/3) sqrt u) for even k and sinh(x)/x with x = (2/3) sqrt u for odd k.
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Section 4.1, Theorem (The singleton transition, label thm:singleton-critical)

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026

open Finset

theorem singleton_transition (Λ : ℝ) (hΛ : 0 < Λ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ Λ * (N : ℝ) ^ ((1 : ℝ) / 3) →
      |diagMoment N k / aTilde N k - Phi k ((k : ℝ) ^ 3 / N)| ≤ ε := by sorry

end CardinCollinsNagatsu2026
