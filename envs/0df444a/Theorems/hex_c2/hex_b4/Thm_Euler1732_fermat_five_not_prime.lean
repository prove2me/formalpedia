-- Prove2me | Theorems.hex_c2.hex_b4.Thm_Euler1732_fermat_five_not_prime
-- name    : Euler1732.fermat_five_not_prime
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T12:03:47.986715+00:00
-- url     : https://prove2.me/theorems/c2b4ac84-bfbc-5e4e-800a-657d1e5a3793
-- title:
--   641 divides the Fermat number 2^32 + 1, so it is not prime (Euler 1732)
-- statement:
--   Let $F_n=2^{2^n}+1$ denote the $n$-th Fermat number. Then
--
--   1. $641$ divides $F_5=2^{32}+1=4294967297$;
--   2. consequently $F_5$ is not prime.
--
--   $$
--   641\mid F_5,\qquad F_5\notin\mathbb{P}.
--   $$
--
--   Fermat had conjectured that every $F_n$ is prime; Euler's observation (1732) is the first counterexample, and it remains the classical example that a pattern verified for $F_0,\dots,F_4$ need not continue.
--
--   **Formalization Note** `Nat.fermatNumber n` is Mathlib's $2^{2^n}+1$.
-- source:
--   L. Euler, Observationes de theoremate quodam Fermatiano aliisque ad numeros primos spectantibus (E26), Commentarii academiae scientiarum Petropolitanae 6 (1738; written 1732), pp. 103-107, https://scholarlycommons.pacific.edu/euler-works/26/ (F_5 = 4294967297 is divisible by 641)

import Mathlib

namespace Euler1732
theorem fermat_five_not_prime : 641 ∣ Nat.fermatNumber 5 ∧ ¬ (Nat.fermatNumber 5).Prime := by sorry
end Euler1732
