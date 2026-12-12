-- Prove2me | Theorems.hex_55.hex_02.Thm_Helfgott_sum_weighted_mu_sq_div_totient_book
-- name    : Helfgott.sum_weighted_mu_sq_div_totient_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T05:27:59.174568+00:00
-- url     : https://prove2.me/theorems/55024e84-e7d9-553c-8305-aa69c2fd378c
-- title:
--   Helfgott.sum_weighted_mu_sq_div_totient_book
-- statement:
--   Lemma 8 of Montgomery--Vaughan (*The large sieve*, Mathematika 20 (1973)), as used in [H, (5.51)]: $$\sum_{r\le R}\Big(1+\frac rR\Big)^{-1}\frac{\mu(r)^2}{\varphi(r)}>\log R+0.25068\qquad(R\ge2),$$ the range $2\le R<100$ being checked numerically ([H, p. 97]). A theorem of the literature.

import Mathlib

open Real Finset MeasureTheory

namespace Helfgott

/-- **[MV73, Lemma 8]**-type lower bound for `∑ (1 + r/R)⁻¹ μ(r)²/φ(r)`. -/
theorem sum_weighted_mu_sq_div_totient_book {R : ℝ} (hR : 2 ≤ R) :
    Real.log R + 0.25068 ≤ ∑ r ∈ (Icc 1 ⌊R⌋₊).filter Squarefree,
      (1 + r / R)⁻¹ * (1 / Nat.totient r : ℝ) := by sorry

end Helfgott
