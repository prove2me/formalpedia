-- Prove2me | Theorems.hex_88.hex_ad.Thm_PrimeEndings_ZetaBridge_card_chars_mod_ten
-- name    : PrimeEndings.ZetaBridge.card_chars_mod_ten
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T17:27:41.617336+00:00
-- url     : https://prove2.me/theorems/88adebfe-f97a-57ba-b4a4-acdd48c9e168
-- title:
--   There are exactly four Dirichlet characters mod 10
-- statement:
--   The number of Dirichlet characters modulo $10$ with values in $\mathbb{C}$ is
--   $$
--   \#\{\chi \bmod 10\}=\varphi(10)=4 .
--   $$
--
--   One character for each of the four endings $1,3,7,9$: these are the four characters through which the last-digit filter and the $L$-functions modulo $10$ split the primes by their last digit.
-- source:
--   Bridge between the accepted last-digit theorems PrimeEndings.Digits.* (pow_four_ending, primitive_roots_ten) and Dirichlet characters mod 10; classical: the unit group mod 10 is cyclic of order 4 (phi(10) = 4), see any text on Dirichlet characters, e.g. Apostol, Introduction to Analytic Number Theory, ch. 6

import Mathlib

namespace PrimeEndings.ZetaBridge
theorem card_chars_mod_ten : Nat.card (DirichletCharacter ℂ 10) = 4 := by sorry
end PrimeEndings.ZetaBridge
