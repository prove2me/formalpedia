-- Prove2me | Theorems.hex_50.hex_ae.Thm_LefebvreLemmas_nt_choose_pred_prime_eq_neg_one_pow
-- name    : LefebvreLemmas.nt_choose_pred_prime_eq_neg_one_pow
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T06:48:33.272513+00:00
-- url     : https://prove2.me/theorems/50ae4bd2-b90a-5313-af33-0f748b1cc2bd
-- title:
--   Choose pred prime eq neg one pow
-- statement:
--   Let $p$ be a prime and $0 \le k \le p - 1$. Then $\binom{p-1}{k} \equiv (-1)^k \pmod p$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **`C(p - 1, k) ≡ (-1)ᵏ (mod p)`.** For a prime `p` and `0 ≤ k ≤ p - 1`, the binomial coefficient `C(p - 1, k)` equals `(-1)ᵏ` in `ZMod p`. -/
theorem nt_choose_pred_prime_eq_neg_one_pow (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : k ≤ p - 1) :
    (((p - 1).choose k : ℕ) : ZMod p) = (-1) ^ k := by
  sorry

end LefebvreLemmas
