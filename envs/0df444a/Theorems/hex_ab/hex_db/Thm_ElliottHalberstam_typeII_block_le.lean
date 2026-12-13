-- Prove2me | Theorems.hex_ab.hex_db.Thm_ElliottHalberstam_typeII_block_le
-- name    : ElliottHalberstam.typeII_block_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:42:33.182513+00:00
-- url     : https://prove2.me/theorems/abdb334e-dc50-590c-9d7f-c0a47eda3635
-- title:
--   One dyadic block of the type II sum
-- statement:
--   Let $Q, U, V \ge 1$, $M \ge U$ and $N \in \mathbb{N}$. Then
--   $$\sum_{q=1}^{Q}\frac{q}{\varphi(q)}\mathop{{\sum}^{*}}\limits_{\chi \bmod q}\Big|\sum_{M<d\le2M}\mu_{>U}(d)\chi(d)\sum_{1\le k\le N/d}(\Lambda_{>V} * \zeta)(k)\chi(k)\Big| \le B_{II}(Q,U,V,N),$$
--   where $B_{II}(Q,U,V,N) = \big(2 + \log(N+1)\big)\log N\,\big(14N + 9QN/\sqrt V + 8QN/\sqrt U + 5Q^2\sqrt N\big)$ (`typeIIBlockBound`), $f_{>U}$ is $f$ restricted to $n > U$, $\zeta \equiv 1$, and $\sum^*$ runs over primitive characters.
--
--   _Role:_ the estimate for one dyadic range of the type II term of Vaughan's identity.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/TypeIIEstimate.lean#L94-L188

import Mathlib
import Definitions.hex_a1.hex_f0.Def_EH_TypeIIEstimate

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.typeII_block_le {Q : ℕ} (hQ : 1 ≤ Q) {U V M : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hM : U ≤ M) (N : ℕ) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ d ∈ Ioc M (2 * M), (high (μ : ArithmeticFunction ℝ) U d : ℂ) * χ (d : ZMod q) *
            ∑ k ∈ Ioc 0 (N / d), ((high Λ V * (ζ : ArithmeticFunction ℝ)) k : ℂ) *
              χ (k : ZMod q)‖ ≤ typeIIBlockBound Q U V N := by sorry
