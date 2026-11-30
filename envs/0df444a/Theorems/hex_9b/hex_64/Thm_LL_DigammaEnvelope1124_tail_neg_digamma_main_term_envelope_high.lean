-- Prove2me | Theorems.hex_9b.hex_64.Thm_LL_DigammaEnvelope1124_tail_neg_digamma_main_term_envelope_high
-- name    : LL_DigammaEnvelope1124.tail_neg_digamma_main_term_envelope_high
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-11-27T12:30:18.889302+00:00
-- url     : https://prove2.me/theorems/9b64bb54-fadc-4864-b18e-bae0a2c5706e
-- title:
--   The digamma main term envelope for $|t|\ge3$
-- statement:
--   For every real $t$ with $|t|\ge3$, writing $w=5/2+it$, $\big|\log w-\frac1{2w}-\frac1{12w^2}-\big(\frac1{-1/2+it}+\frac1{1/2+it}+\frac1{3/2+it}\big)\big|+\frac2{9375}\le\log|t|+\frac32$, with the principal logarithm.
-- source:
--   H. A. Helfgott, Major arcs for Goldbach's problem, arXiv:1305.2897, page 34, display (4.10), the range from 3 on.

import Mathlib

open Complex

namespace LL_DigammaEnvelope1124
theorem tail_neg_digamma_main_term_envelope_high (t : ℝ) (h3 : 3 ≤ |t|) :
    ‖Complex.log ((5 / 2 : ℂ) + t * I) - 1 / (2 * ((5 / 2 : ℂ) + t * I)) -
          1 / (12 * ((5 / 2 : ℂ) + t * I) ^ 2) -
        (((-1 / 2 : ℂ) + t * I)⁻¹ + ((1 / 2 : ℂ) + t * I)⁻¹ + ((3 / 2 : ℂ) + t * I)⁻¹)‖ +
      2 / 9375 ≤ Real.log |t| + 3 / 2 := by sorry
end LL_DigammaEnvelope1124
