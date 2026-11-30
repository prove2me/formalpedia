-- Prove2me | Theorems.hex_bf.hex_05.Thm_LefebvreVariations_carmichael_conjecture_of_le_10000
-- name    : LefebvreVariations.carmichael_conjecture_of_le_10000
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:30:43.56086+00:00
-- url     : https://prove2.me/theorems/bf0579c9-c723-475a-8117-3652b1e58847
-- title:
--   Lefebvre's variations, No. 303 — on a theme by Carmichael: every totient value phi(n) with n at most 10000 is attained by another integer
-- statement:
--   For every integer $n$ with $1\le n\le 10000$ there is an integer $m\neq n$ with the same Euler totient:
--   $$
--   \forall\, 1\le n\le 10^{4}\ \ \exists\, m\neq n:\quad \varphi(m)=\varphi(n).
--   $$
--
--   Carmichael's conjecture says that no totient value is attained exactly once. For odd $n$ one can take $m=2n$; the content of the finite statement is for even $n$ (for example $\varphi(2)=\varphi(1)=1$, and for $n=4$ one has $\varphi(3)=\varphi(4)=\varphi(6)=2$). The conjecture is known to hold for all $n$ below very large bounds, so this is a small finite verification of the parent.
--
--   **Formalization Note** `Nat.totient`, with `n : ℕ`, `0 < n`, `n ≤ 10000`; the witness `m` is a natural number different from `n` (possibly larger than $10^4$, e.g. $m=2n$). The hypothesis `0 < n` matches the parent.
--
--   **Why this is a variation.** Variation on CarmichaelConjecture.carmichael_conjecture (Open): for every n > 0 some m != n has phi(m) = phi(n); here restricted to n <= 10000, a formal special case of the parent (same statement with an upper bound on n). Verified by exhaustive computation (to 10^5); the parent remains open.
--    Note: the literature (Ford, Schlafly–Wagon) verifies Carmichael's conjecture far beyond this bound; it is published here as a finite check of an open platform problem (witnesses re-verified by computation for n <= 10000, with m <= 10^6).
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   R. D. Carmichael, On Euler's phi-function, Bull. AMS 13 (1907) (the conjecture; cited from memory). Verified by the scout by computer for all n <= 10^5 with witnesses m <= 1.5*10^6 (no totient value attained once). Known larger verifications and lower bounds on a counterexample (Schlafly–Wagon, Ford) are cited from memory only and not used.

import Mathlib

namespace LefebvreVariations

/-- Carmichael's conjecture for n <= 10000: every totient value phi(n) is attained by some other integer m != n.
-/
theorem carmichael_conjecture_of_le_10000 :
    ∀ n : ℕ, 0 < n → n ≤ 10000 → ∃ m : ℕ, m ≠ n ∧ Nat.totient m = Nat.totient n := by
  sorry

end LefebvreVariations
