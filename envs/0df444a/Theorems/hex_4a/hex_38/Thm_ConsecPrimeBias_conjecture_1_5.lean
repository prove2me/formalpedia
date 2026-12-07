-- Prove2me | Theorems.hex_4a.hex_38.Thm_ConsecPrimeBias_conjecture_1_5
-- name    : ConsecPrimeBias.conjecture_1_5
-- status  : Open
-- author  : @LG
-- created : 2026-12-07T16:57:23.540508+00:00
-- url     : https://prove2.me/theorems/4a3891d3-d88e-510b-9d96-a93f56220669
-- title:
--   Conjecture 1.5 — reversal symmetry of consecutive-prime patterns
-- statement:
--   Conjecture 1.5 of Lemke Oliver–Soundararajan: for a tuple $\mathbf a$ of reduced residue classes and $\mathbf a^{\mathrm{opp}}=(-a_r,\dots,-a_1)$, $\pi(x;q,\mathbf a)=\pi(x;q,\mathbf a^{\mathrm{opp}})+O(x^{1/2+\varepsilon})$ for every $\varepsilon>0$.
-- source:
--   Lemke Oliver & Soundararajan, Unexpected biases in the distribution of consecutive primes, arXiv:1603.03720 (2016), https://arxiv.org/abs/1603.03720, Conjecture 1.5

import Mathlib
import Definitions.hex_b3.hex_71.Def_ConsecPrimeBias_Defs
open ConsecPrimeBias
open Filter

namespace ConsecPrimeBias
theorem conjecture_1_5 (q r : ℕ) (a : Fin r → ZMod q)
    (ha : ∀ i, IsUnit (a i)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      |(piConsec x q r a : ℝ) - (piConsec x q r (oppPattern a) : ℝ)| ≤ C * x ^ (1 / 2 + ε) := by sorry
end ConsecPrimeBias
