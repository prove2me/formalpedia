-- Prove2me | Theorems.hex_78.hex_38.Thm_ThreePrimes_norm_S_le
-- name    : ThreePrimes.norm_S_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:16:26.814686+00:00
-- url     : https://prove2.me/theorems/783804c8-19cb-565e-b716-f322355376eb
-- title:
--   Vinogradov's estimate for S(N, α)
-- statement:
--   Here $e(x) = e^{2\pi i x}$, $\|x\|$ is the distance from $x$ to the nearest integer (`distInt`), and $\alpha$ is close to a reduced fraction: $(a, q) = 1$, $q \ge 2$ and $|\alpha - a/q| \le 1/q^2$. For $N, U, V \ge 1$ with $UV \le N$, with $S(N, \alpha) = \sum_{1 \le n \le N} \Lambda(n) e(n\alpha)$, $T_I(q, N, U) = (4U/q + 1)\cdot 4q(1 + \log 2q) + 4q + (8N/q)(1 + \log U)$ (`TI`) and $W_{II}(q, N, U, V) = 8N/q + 16N(1 + \log 2q)/U + 2N/V + 4q(1 + \log 2q)$ (`WII`),
--   $$|S(N, \alpha)| \le V\log N + 4\log(N + 1)T_I(q, N, U) + \log(N + 1)T_I(q, N, UV) + (\lfloor\log_2 N\rfloor + 1)\log N\sqrt{N W_{II}(q, N, U, V)}.$$
--
--   _Reference:_ Vinogradov (1937), in Vaughan's form; see Davenport, *Multiplicative Number Theory*, ch. 25.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Vinogradov.lean#L429-L454

import Mathlib
import Definitions.hex_04.hex_2f.Def_TP_ThreePrimes_Vinogradov

open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ThreePrimes

theorem ThreePrimes.norm_S_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {N U V : ℕ} (hN : 1 ≤ N) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hUV : U * V ≤ N) :
    ‖S N α‖ ≤ V * Real.log N + 4 * Real.log (N + 1) * TI q N U +
      Real.log (N + 1) * TI q N (U * V) +
      (Nat.log 2 N + 1) * (Real.log N * √(N * WII q N U V)) := by sorry
