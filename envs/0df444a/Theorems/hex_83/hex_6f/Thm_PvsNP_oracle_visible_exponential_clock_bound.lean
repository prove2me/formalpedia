-- Prove2me | Theorems.hex_83.hex_6f.Thm_PvsNP_oracle_visible_exponential_clock_bound
-- name    : PvsNP.oracle_visible_exponential_clock_bound
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T23:31:18.053089+00:00
-- url     : https://prove2.me/theorems/836f4fc9-823b-5f24-b3fa-55ef315ed207
-- title:
--   The query-length cap bounds all visible padded clocks uniformly
-- statement:
--   Give each source computation an index, a positive integer clock degree d, a nonnegative coefficient c, and an input length m. Its time bound is 2^(c(m+1)^d). Its reserved coding address has a witness field of length 2^(4+index+2^d+(c+1)(m+1)). If the field fits in a query-length cap W, then the clock is at most 2^(r^floor(log₂ r)), where r=floor(log₂ W).
--
--   The upper bound depends only on the cap and applies simultaneously to every visible source computation.
-- source:
--   An oracle separates the sparse speedup from the full native frontier, section Coding addresses and clock bound, recorded-diagonal-exp-ue-oracle-distinction.md.

import Mathlib

set_option autoImplicit false

theorem PvsNP.oracle_visible_exponential_clock_bound (index coefficient degree inputLength cap : ℕ)
    (degreePositive : 0 < degree)
    (visible : 2 ^ (4 + index + 2 ^ degree + (coefficient + 1) * (inputLength + 1)) ≤ cap) :
    2 ^ (coefficient * (inputLength + 1) ^ degree) ≤
      2 ^ ((Nat.log 2 cap) ^ (Nat.log 2 (Nat.log 2 cap))) := by sorry
