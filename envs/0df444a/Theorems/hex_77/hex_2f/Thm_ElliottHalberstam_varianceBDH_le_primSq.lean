-- Prove2me | Theorems.hex_77.hex_2f.Thm_ElliottHalberstam_varianceBDH_le_primSq
-- name    : ElliottHalberstam.varianceBDH_le_primSq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:55:15.897717+00:00
-- url     : https://prove2.me/theorems/772f923f-1d5b-56e9-ab66-4e950ae34bd6
-- title:
--   Reducing the variance to primitive characters
-- statement:
--   For real $x > 2$ and natural $Q \le x$, with $V(x, Q) = \sum_{q \le Q} \sum_{a \bmod q,\ (a, q) = 1} \big(\psi(x; q, a) - \psi(x)/\varphi(q)\big)^2$ (`varianceBDH`) and $\Pi(x, d) = \sum_{\chi \bmod d \text{ primitive}} |\psi(x, \chi)|^2$,
--   $$V(x, Q) \le 2 \sum_{k \le Q} \frac{1}{\varphi(k)} \sum_{2 \le d \le Q/k} \frac{\Pi(x, d)}{\varphi(d)} + 18(\log x)^4\,Q.$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ElliottHalberstam/ElliottHalberstam/BarbanDavenportHalberstam.lean#L447-L478

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.varianceBDH_le_primSq {x : ℝ} (hx : 2 < x) {Q : ℕ} (hQ : (Q : ℝ) ≤ x) :
    varianceBDH x Q ≤
      2 * ∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹ *
          ∑ d ∈ Icc 2 (Q / k), ((d.totient : ℝ))⁻¹ * primSq x d +
        18 * Real.log x ^ 4 * Q := by sorry
