-- Prove2me | Theorems.hex_87.hex_fc.Thm_MultiunitProphetEVT_U_eventually_pos
-- name    : MultiunitProphetEVT.U_eventually_pos
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:33:53.673322+00:00
-- url     : https://prove2.me/theorems/87fcfc71-b011-51ba-86a8-c2e7b668d81b
-- title:
--   The high quantile $U(n)=F^{\leftarrow}(1-1/n)$ is eventually positive
-- statement:
--   Let $F$ be a distribution on $[0,\infty)$ that satisfies the extreme value condition: there are $a_n>0$ and $b_n$ with $F^n(a_nx+b_n)\to G_\gamma(x)$ for every $x$. Then the high quantile
--
--   $$U(n)=F^{\leftarrow}\Big(1-\frac1n\Big)=\inf\Big\{x: F(x)\ge 1-\frac1n\Big\}$$
--
--   is strictly positive for all sufficiently large $n$.
--
--   The extreme value condition rules out the point mass at $0$, so $F(0)<1$, and every quantile of level above $F(0)$ is positive. The fact is used whenever the asymptotics of the paper are divided by $U(n)$, for instance in the ratios $V^{dp}(n,k)/\mu_{n,k}$ of Theorem 3.1.
--
--   **Formalization Note.** $F$ is a probability measure $\mu$ on $\mathbb R$ with $\mu(-\infty,0)=0$; the extreme value condition is `InD μ (evdCDF γ)`, and $U$ is `U μ`.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, Section 6.1, p. 13 (PDF 13): definition U(n) := F←(1 − 1/n) and its use as the normalization in Propositions 6.3–6.9 and Theorem 6.10.

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

theorem U_eventually_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (γ : ℝ)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    ∀ᶠ n : ℕ in atTop, 0 < U μ n := by sorry

end MultiunitProphetEVT
