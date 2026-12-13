-- Prove2me | Theorems.hex_8d.hex_f0.Thm_ThreePrimes_norm_sum_typeI_log_le
-- name    : ThreePrimes.norm_sum_typeI_log_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:16:26.601458+00:00
-- url     : https://prove2.me/theorems/8df0aece-4b38-522b-b18e-6a33a4de6bdb
-- title:
--   The type I term μ_{≤U} * log
-- statement:
--   Here $e(x) = e^{2\pi i x}$, $\|x\|$ is the distance from $x$ to the nearest integer (`distInt`), and $\alpha$ is close to a reduced fraction: $(a, q) = 1$, $q \ge 2$ and $|\alpha - a/q| \le 1/q^2$. Here $f_{\le U}$ and $f_{>U}$ are $f$ restricted to $n \le U$ and to $n > U$ (`low`, `high`), $*$ is Dirichlet convolution and $\mathbf 1$ the constant function. If $1 \le N$ and $U \le N$, then with $T_I(q, N, U) = (4U/q + 1)\cdot 4q(1 + \log 2q) + 4q + (8N/q)(1 + \log U)$ (`TI`),
--   $$\Big|\sum_{1 \le n \le N} (\mu_{\le U} * \log)(n)\, e(n\alpha)\Big| \le 4\log(N + 1)\,T_I(q, N, U).$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Vinogradov.lean#L109-L165

import Mathlib
import Definitions.hex_04.hex_2f.Def_TP_ThreePrimes_Vinogradov

open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ThreePrimes

theorem ThreePrimes.norm_sum_typeI_log_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {N U : ℕ} (hN : 1 ≤ N) (hU : U ≤ N) :
    ‖∑ n ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U * ArithmeticFunction.log) n : ℂ) * e (n * α)‖ ≤
      4 * Real.log (N + 1) * TI q N U := by sorry
