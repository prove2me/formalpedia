-- Prove2me | Theorems.hex_cc.hex_b7.Thm_ThreePrimes_S_vaughan
-- name    : ThreePrimes.S_vaughan
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:16:26.521156+00:00
-- url     : https://prove2.me/theorems/ccb7b866-f0f9-5fab-88b6-7f1de80a96c0
-- title:
--   Vaughan's identity for S(N, α)
-- statement:
--   Here $f_{\le U}$ and $f_{>U}$ are $f$ restricted to $n \le U$ and to $n > U$ (`low`, `high`), $*$ is Dirichlet convolution and $\mathbf 1$ the constant function. For all $N, U, V$ and $\alpha$, with $S(N, \alpha) = \sum_{1 \le n \le N} \Lambda(n) e(n\alpha)$ and $\Sigma[f] = \sum_{1 \le n \le N} f(n)e(n\alpha)$,
--   $$S(N, \alpha) = \Sigma[\Lambda_{\le V}] + \Sigma[\mu_{\le U} * \log] - \Sigma[\mu_{\le U} * \Lambda_{\le V} * \mathbf 1] + \Sigma[\mu_{>U} * \Lambda_{>V} * \mathbf 1].$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Vinogradov.lean#L47-L65

import Mathlib
import Definitions.hex_04.hex_2f.Def_TP_ThreePrimes_Vinogradov

open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ThreePrimes

theorem ThreePrimes.S_vaughan (N U V : ℕ) (α : ℝ) :
    S N α = ∑ n ∈ Ioc 0 N, (low Λ V n : ℂ) * e (n * α)
      + ∑ n ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U * ArithmeticFunction.log) n : ℂ) * e (n * α)
      - ∑ n ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U * low Λ V *
          (ζ : ArithmeticFunction ℝ)) n : ℂ) * e (n * α)
      + ∑ n ∈ Ioc 0 N, ((high (μ : ArithmeticFunction ℝ) U * high Λ V *
          (ζ : ArithmeticFunction ℝ)) n : ℂ) * e (n * α) := by sorry
