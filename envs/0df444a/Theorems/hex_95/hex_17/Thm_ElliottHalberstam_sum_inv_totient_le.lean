-- Prove2me | Theorems.hex_95.hex_17.Thm_ElliottHalberstam_sum_inv_totient_le
-- name    : ElliottHalberstam.sum_inv_totient_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:29:14.554832+00:00
-- url     : https://prove2.me/theorems/95176e24-d8eb-514c-84b8-a8e21b5b76ae
-- title:
--   Σ_{q ≤ Q} 1/φ(q) ≤ (log₂ Q + 1)(1 + log Q)
-- statement:
--   For every natural number $Q$,
--   $$\sum_{q=1}^{Q} \frac{1}{\varphi(q)} \le \big(\lfloor \log_2 Q \rfloor + 1\big)\,(1 + \log Q).$$
--
--   _Role:_ the explicit bound for the harmonic sum over $\varphi(q)$ that appears throughout the Bombieri–Vinogradov estimates.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/DivisorBounds.lean#L149-L169

import Mathlib

open Finset

theorem ElliottHalberstam.sum_inv_totient_le (Q : ℕ) :
    ∑ q ∈ Icc 1 Q, ((q.totient : ℝ))⁻¹ ≤ ((Nat.log 2 Q : ℝ) + 1) * (1 + Real.log Q) := by sorry
