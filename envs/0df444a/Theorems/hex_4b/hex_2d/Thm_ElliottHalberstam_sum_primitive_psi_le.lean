-- Prove2me | Theorems.hex_4b.hex_2d.Thm_ElliottHalberstam_sum_primitive_psi_le
-- name    : ElliottHalberstam.sum_primitive_psi_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:43:47.13015+00:00
-- url     : https://prove2.me/theorems/4b2d6251-b469-5886-83d5-bf529c02702f
-- title:
--   The average of |ψ(N, χ)| over primitive characters
-- statement:
--   For $Q, U, V \ge 1$ and $N \in \mathbb{N}$,
--   $$\sum_{q=2}^{Q}\frac{q}{\varphi(q)}\mathop{{\sum}^{*}}\limits_{\chi \bmod q}\Big|\sum_{n=1}^{N}\Lambda(n)\chi(n)\Big| \le Q^2\psi(V) + Q^3 U\big(\log N + \psi(V)\big) + \big(\lfloor\log_2 N\rfloor + 1\big)B_{II}(Q,U,V,N),$$
--   where $\psi(V) = \sum_{e \le V}\Lambda(e)$, $B_{II}(Q,U,V,N) = \big(2 + \log(N+1)\big)\log N\,\big(14N + 9QN/\sqrt V + 8QN/\sqrt U + 5Q^2\sqrt N\big)$ (`typeIIBlockBound`) and $\sum^*$ runs over primitive characters.
--
--   _Role:_ combines Vaughan's identity, the type I bounds and the type II estimate.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/PrimitiveSum.lean#L95-L171

import Mathlib
import Definitions.hex_a1.hex_f0.Def_EH_TypeIIEstimate

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.sum_primitive_psi_le {Q : ℕ} (hQ : 1 ≤ Q) {U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (N : ℕ) :
    ∑ q ∈ Icc 2 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ n ∈ Ioc 0 N, (Λ n : ℂ) * χ (n : ZMod q)‖ ≤
      (Q : ℝ) ^ 2 * ∑ e ∈ Ioc 0 V, Λ e +
        (Q : ℝ) ^ 3 * (U * (Real.log N + ∑ e ∈ Ioc 0 V, Λ e)) +
        (Nat.log 2 N + 1 : ℕ) * typeIIBlockBound Q U V N := by sorry
