-- Prove2me | Theorems.hex_a8.hex_50.Thm_TCS500_Atlas_bounded_prime_factor_not_in_P
-- name    : TCS500.Atlas.bounded_prime_factor_not_in_P
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:14:17.562823+00:00
-- url     : https://prove2.me/theorems/a850e5b4-d529-5288-b045-e69e130b64e4
-- title:
--   Uniform deterministic lower bound for bounded prime-factor decision
-- statement:
--   The total language of inputs encoding n ≥ 2 with a prime divisor at most b is outside Atlas deterministic polynomial time. This is an open lower bound for this particular candidate for separating P and NP intersect coNP.
-- source:
--   TCS500 #441, P versus NP intersect coNP, https://prove2.me/theorems/43bf2707-49ec-5c11-8561-1846942af149 . For recursive primality certificates see V. R. Pratt, Every Prime Has a Succinct Certificate, SIAM Journal on Computing 4 (1975), 214–220, https://doi.org/10.1137/0204018 .

import Mathlib
import Definitions.hex_6c.hex_bf.Def_AtlasPrattFactorThreshold

open AtlasPratt AtlasA

theorem TCS500.Atlas.bounded_prime_factor_not_in_P :
    ¬ P threshold := by sorry
