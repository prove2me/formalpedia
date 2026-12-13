-- Prove2me | Theorems.hex_82.hex_3a.Thm_ElliottHalberstam_typeII_le
-- name    : ElliottHalberstam.typeII_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:43:05.070587+00:00
-- url     : https://prove2.me/theorems/823a1309-8e49-55ae-a767-ae447b0bad3b
-- title:
--   The type II estimate for Vaughan's identity
-- statement:
--   For $Q, U, V \ge 1$ and $N \in \mathbb{N}$,
--   $$\sum_{q=1}^{Q}\frac{q}{\varphi(q)}\mathop{{\sum}^{*}}\limits_{\chi \bmod q}\Big|\sum_{n=1}^{N}(\mu_{>U} * \Lambda_{>V} * \zeta)(n)\,\chi(n)\Big| \le \big(\lfloor\log_2 N\rfloor + 1\big)\,B_{II}(Q,U,V,N),$$
--   where $B_{II}(Q,U,V,N) = \big(2 + \log(N+1)\big)\log N\,\big(14N + 9QN/\sqrt V + 8QN/\sqrt U + 5Q^2\sqrt N\big)$ (`typeIIBlockBound`), $f_{>U}$ is $f$ restricted to $n > U$, $\zeta \equiv 1$, and $\sum^*$ runs over primitive characters.
--
--   _Role:_ the bilinear (type II) part of the large-moduli estimate in Bombieri–Vinogradov.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/TypeIIEstimate.lean#L191-L250

import Mathlib
import Definitions.hex_a1.hex_f0.Def_EH_TypeIIEstimate

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.typeII_le {Q : ℕ} (hQ : 1 ≤ Q) {U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (N : ℕ) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ n ∈ Ioc 0 N, ((high (μ : ArithmeticFunction ℝ) U * high Λ V *
            (ζ : ArithmeticFunction ℝ)) n : ℂ) * χ (n : ZMod q)‖ ≤
      (Nat.log 2 N + 1 : ℕ) * typeIIBlockBound Q U V N := by sorry
