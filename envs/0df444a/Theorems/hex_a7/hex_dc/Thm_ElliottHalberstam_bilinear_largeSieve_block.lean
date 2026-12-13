-- Prove2me | Theorems.hex_a7.hex_dc.Thm_ElliottHalberstam_bilinear_largeSieve_block
-- name    : ElliottHalberstam.bilinear_largeSieve_block
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:40:46.423732+00:00
-- url     : https://prove2.me/theorems/a7dc40df-131f-51f0-b3f0-235d1e596a23
-- title:
--   The bilinear large sieve on a dyadic block M < d ≤ 2M
-- statement:
--   Let $Q, M \ge 1$, $N \in \mathbb{N}$ and complex sequences $\alpha, \beta$. Then
--   $$\sum_{q=1}^{Q}\frac{q}{\varphi(q)}\mathop{{\sum}^{*}}\limits_{\chi}\Big|\sum_{M<d\le2M}\alpha_d\chi(d)\sum_{1\le k\le N/d}\beta_k\chi(k)\Big| \le \Big(2 + \log\big(\lfloor N/M\rfloor + 1\big)\Big)\sqrt{4(2M+1) + 5Q^2 + 4}\,\sqrt{4(\lfloor N/M\rfloor+1) + 5Q^2 + 4}\;\|\alpha\|_2\|\beta\|_2,$$
--   with $\|\alpha\|_2$ over $M < d \le 2M$, $\|\beta\|_2$ over $1 \le k \le N/M$, and $N/d$, $N/M$ integer division.
--
--   _Role:_ the estimate for one dyadic block of the type II sum.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/DyadicBlock.lean#L33-L80

import Mathlib
import Definitions.hex_b0.hex_db.Def_EH_Decoupling

open Finset
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.bilinear_largeSieve_block {Q : ℕ} (hQ : 1 ≤ Q) {M : ℕ} (hM : 1 ≤ M) (N : ℕ)
    (α β : ℕ → ℂ) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ d ∈ Ioc M (2 * M), α d * χ (d : ZMod q) *
            ∑ k ∈ Ioc 0 (N / d), β k * χ (k : ZMod q)‖ ≤
      (2 + Real.log ((N / M + 1 : ℕ) : ℝ)) *
        (√(4 * ((2 * M + 1 : ℕ) : ℝ) + 5 * (Q : ℝ) ^ 2 + 4) *
          √(4 * ((N / M + 1 : ℕ) : ℝ) + 5 * (Q : ℝ) ^ 2 + 4) *
          (√(∑ d ∈ Ioc M (2 * M), ‖α d‖ ^ 2) * √(∑ k ∈ Ioc 0 (N / M), ‖β k‖ ^ 2))) := by sorry
