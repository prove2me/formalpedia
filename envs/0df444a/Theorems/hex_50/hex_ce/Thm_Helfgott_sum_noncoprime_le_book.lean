-- Prove2me | Theorems.hex_50.hex_ce.Thm_Helfgott_sum_noncoprime_le_book
-- name    : Helfgott.sum_noncoprime_le_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T14:12:32.939591+00:00
-- url     : https://prove2.me/theorems/50cea8fc-149c-5467-95c4-75baecb3a6cf
-- title:
--   Non-coprime part: $\sum_{(n,q)>1}\Lambda(n)\,|\eta(n/y)|\le 6.2\,K\log q+1$
-- statement:
--   ## Non-coprime contribution bound
--
--   Let $y\ge10^{25}$, $q\ge1$, and $K$ a positive integer with $y^2\le 2^K$. Write $\eta(u)=\int_0^\infty\eta_2(u/w)\varphi(w)\,dw/w$ and $c_n=\Lambda(n)\,\eta(n/y)$. Then
--   $$\sum_{n\ge1}\bigl|c_n-c_n^{(\mathrm{cop})}\bigr|\;\le\;6.2\,K\log q+1,$$
--   where $c_n^{(\mathrm{cop})}=c_n$ if $(n,q)=1$ and $0$ otherwise.
--
--   **Proof outline.** Only prime powers $n=p^k\le y^2$ with $p\mid q$ contribute non-trivially (for such $n$, $p^k\mid q^K$ since $2^k\le p^k\le y^2\le 2^K$ implies $k\le K$). The divisor-bound gives
--   $$\sum_{n\mid q^K,\,n\le y^2}\Lambda(n)\,|c_n|\;\le\;6.2\sum_{d\mid q^K}\Lambda(d)=6.2\,K\log q,$$
--   using $|\eta|\le6.2$ and $\sum_{d\mid m}\Lambda(d)=\log m$. The tail $n>y^2$ is bounded by the Gaussian decay $|\eta(u)|\le144u^2e^{-u^2/2}$: since $\Lambda(n)\le n$ and $n\le(n/y)^2$, the tail is at most
--   $$\frac{55296}{y^2}\sum_{n\ge1}n^3e^{-n/2}\;\le\;\frac{55296\cdot384\cdot5}{y^2}\le1$$
--   for $y\ge10^{25}$, using $n^3e^{-n/2}\le384e^{-n/4}$ and $\sum_{n\ge1}e^{-n/4}\le5$.
--
--   Released as **Open** (the full proof on the platform requires porting the $\eta$-bounds $|\eta(u)|\le6.2$ and $|\eta(u)|\le144u^2e^{-u^2/2}$ from `SupNorms.lean` to the platform's `etaU`).
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/BaseGap2.lean` theorem `sum_noncoprime_le` (lines 41–146).
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/BaseGap2.lean sum_noncoprime_le

import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
import Definitions.hex_71.hex_3f.Def_Helfgott_coprimePart
open MeasureTheory
open scoped BigOperators Classical ArithmeticFunction.vonMangoldt

namespace Helfgott

theorem sum_noncoprime_le_book {y : ℝ} (hy : (1e25 : ℝ) ≤ y) {q K : ℕ} (hq : 1 ≤ q)
    (hK : y ^ 2 ≤ 2 ^ K) :
    ∑' n, ‖((ArithmeticFunction.vonMangoldt n * etaU (n / y) : ℝ) : ℂ) -
      coprimePart q (fun n => ((ArithmeticFunction.vonMangoldt n * etaU (n / y) : ℝ) : ℂ)) n‖
      ≤ 6.2 * K * Real.log q + 1 := by sorry

end Helfgott
