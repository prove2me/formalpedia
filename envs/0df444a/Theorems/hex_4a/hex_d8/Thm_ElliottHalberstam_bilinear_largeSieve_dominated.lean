-- Prove2me | Theorems.hex_4a.hex_d8.Thm_ElliottHalberstam_bilinear_largeSieve_dominated
-- name    : ElliottHalberstam.bilinear_largeSieve_dominated
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:40:24.446252+00:00
-- url     : https://prove2.me/theorems/4ad80a2d-68fb-51bb-bf90-22d7f72712c7
-- title:
--   The bilinear large sieve for coefficients dominated by a and b
-- statement:
--   Let $Q \ge 1$, $D, P \in \mathbb{N}$ and complex sequences $a, b, a', b'$ with $|a'_d| \le |a_d|$ and $|b'_k| \le |b_k|$. Then
--   $$\sum_{q=1}^{Q}\frac{q}{\varphi(q)}\mathop{{\sum}^{*}}\limits_{\chi}\Big|\sum_{d<D} a'_d\chi(d)\Big|\Big|\sum_{k<P} b'_k\chi(k)\Big| \le \sqrt{4D + 5Q^2 + 4}\sqrt{4P + 5Q^2 + 4}\Big(\sum_{d<D}|a_d|^2\Big)^{1/2}\Big(\sum_{k<P}|b_k|^2\Big)^{1/2},$$
--   where $\sum^*$ runs over primitive characters modulo $q$.
--
--   _Role:_ the form of the bilinear large sieve applied to twisted coefficients after decoupling.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Decoupling.lean#L275-L290

import Mathlib
import Definitions.hex_b0.hex_db.Def_EH_Decoupling

open Finset
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.bilinear_largeSieve_dominated {Q : ℕ} (hQ : 1 ≤ Q) (D P : ℕ) (a b a' b' : ℕ → ℂ)
    (ha : ∀ d, ‖a' d‖ ≤ ‖a d‖) (hb : ∀ k, ‖b' k‖ ≤ ‖b k‖) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ d ∈ range D, a' d * χ (d : ZMod q)‖ * ‖∑ k ∈ range P, b' k * χ (k : ZMod q)‖ ≤
      √(4 * D + 5 * (Q : ℝ) ^ 2 + 4) * √(4 * P + 5 * (Q : ℝ) ^ 2 + 4) *
        (√(∑ d ∈ range D, ‖a d‖ ^ 2) * √(∑ k ∈ range P, ‖b k‖ ^ 2)) := by sorry
