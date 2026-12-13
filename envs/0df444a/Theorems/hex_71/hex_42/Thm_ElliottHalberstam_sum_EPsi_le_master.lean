-- Prove2me | Theorems.hex_71.hex_42.Thm_ElliottHalberstam_sum_EPsi_le_master
-- name    : ElliottHalberstam.sum_EPsi_le_master
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:49:25.524538+00:00
-- url     : https://prove2.me/theorems/7142d0ab-512a-579c-81c2-cefbb03e4cfa
-- title:
--   The explicit inequality behind Bombieri–Vinogradov
-- statement:
--   For real $x$, $Q \in \mathbb{N}$ and $Q_1, U, V \ge 1$, with $N = \lfloor x \rfloor$,
--   $$\sum_{q=1}^{Q}E_\psi(x;q) \le \Big(\sum_{k=1}^{Q}\frac1{\varphi(k)}\Big)\Big(\sum_{d=2}^{Q_1} d\,E_\psi(x;d) + \big(\lfloor\log_2 Q\rfloor+1\big)\mathrm{moduliBlockBound}(Q,Q_1,U,V,N)\Big) + Q^2\log N,$$
--   where $\mathrm{moduliBlockBound}(D, Q_1, U, V, N) = 4D\,\psi(V) + 8D^2 U(\log N + \psi(V)) + (\lfloor\log_2 N\rfloor + 1)(2 + \log(N+1))\log N\,\big(14N/Q_1 + 18N/\sqrt V + 16N/\sqrt U + 20D\sqrt N\big)$, with $\psi(V) = \sum_{e \le V}\Lambda(e)$. No hypothesis is used: the small moduli $d \le Q_1$ are left as error terms.
--
--   _Role:_ the unconditional core of Bombieri–Vinogradov; inserting Siegel–Walfisz for $d \le Q_1$ gives the theorem.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Master.lean#L47-L71

import Mathlib
import Definitions.hex_d7.hex_b6.Def_EH_LargeModuli
import Definitions.hex_02.hex_0f.Def_EH_Conductor

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.sum_EPsi_le_master (x : ℝ) (Q : ℕ) {Q₁ U V : ℕ} (hQ₁ : 1 ≤ Q₁) (hU : 1 ≤ U)
    (hV : 1 ≤ V) :
    ∑ q ∈ Icc 1 Q, EPsi x q ≤
      (∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹) *
        (∑ d ∈ Icc 2 Q₁, (d : ℝ) * EPsi x d +
          (Nat.log 2 Q + 1 : ℕ) * moduliBlockBound Q Q₁ U V ⌊x⌋₊) +
      (Q : ℝ) ^ 2 * Real.log (⌊x⌋₊ : ℝ) := by sorry
