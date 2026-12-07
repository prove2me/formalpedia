-- Prove2me | Theorems.hex_97.hex_f7.Thm_ConsecPrimeBias_conjecture_1_2
-- name    : ConsecPrimeBias.conjecture_1_2
-- status  : Open
-- author  : @LG
-- created : 2026-12-07T16:55:56.686963+00:00
-- url     : https://prove2.me/theorems/97f77bf9-577e-5441-88ea-e818b3240add
-- title:
--   Conjecture 1.2 — the robust consecutive-prime bias for q = 3, 4
-- statement:
--   Conjecture 1.2 of Lemke Oliver–Soundararajan: for $q\in\{3,4\}$ and $a\equiv\pm1\pmod q$, for every $x\ge5$ one has $\pi(x;q,(a,-a))>\pi(x;q,(a,a))$. Unlike Chebyshev's bias, this consecutive-prime bias is conjectured to hold always, from the very start.
-- source:
--   Lemke Oliver & Soundararajan, Unexpected biases in the distribution of consecutive primes, arXiv:1603.03720 (2016), https://arxiv.org/abs/1603.03720, Conjecture 1.2

import Mathlib
import Definitions.hex_b3.hex_71.Def_ConsecPrimeBias_Defs
open ConsecPrimeBias

namespace ConsecPrimeBias
theorem conjecture_1_2 (q : ℕ) (hq : q = 3 ∨ q = 4) (a : ZMod q)
    (ha : a = 1 ∨ a = -1) :
    ∀ x : ℝ, 5 ≤ x → piConsec x q 2 ![a, -a] > piConsec x q 2 ![a, a] := by sorry
end ConsecPrimeBias
