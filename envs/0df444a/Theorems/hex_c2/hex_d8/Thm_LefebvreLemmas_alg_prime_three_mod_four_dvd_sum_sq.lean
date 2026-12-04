-- Prove2me | Theorems.hex_c2.hex_d8.Thm_LefebvreLemmas_alg_prime_three_mod_four_dvd_sum_sq
-- name    : LefebvreLemmas.alg_prime_three_mod_four_dvd_sum_sq
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:28.784656+00:00
-- url     : https://prove2.me/theorems/c2d85159-fac5-5ea5-a27e-8f71c474ddd5
-- title:
--   Prime three mod four dvd sum sq
-- statement:
--   Let $p$ be a prime with $p \equiv 3 \pmod 4$ and $x, y \in \mathbb{Z}$. If $p \mid x^2 + y^2$, then
--   $p \mid x$ and $p \mid y$. (Otherwise $-1$ would be a square modulo $p$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (classical lemma in the theory of sums of two squares; e.g. Hardy & Wright, An Introduction to the Theory of Numbers, Ch. 20).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_prime_three_mod_four_dvd_sum_sq (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (x y : ℤ)
    (h : (p : ℤ) ∣ x ^ 2 + y ^ 2) : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by sorry
end LefebvreLemmas
