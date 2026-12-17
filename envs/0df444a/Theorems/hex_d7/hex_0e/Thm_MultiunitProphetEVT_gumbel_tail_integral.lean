-- Prove2me | Theorems.hex_d7.hex_0e.Thm_MultiunitProphetEVT_gumbel_tail_integral
-- name    : MultiunitProphetEVT.gumbel_tail_integral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:25:24.528809+00:00
-- url     : https://prove2.me/theorems/d70e139d-dd4c-5cce-b0bd-c8bb087cc12d
-- title:
--   Gumbel domain: $\int_x^\infty\bar F<\infty$ and $n\int_{cU(n)}^\infty\bar F=o(U(n))$ for $c>1$
-- statement:
--   Let $F$ be a distribution over $\mathbb R_+$ satisfying the extreme value condition with $\gamma=0$ (Gumbel domain). Let $\bar F=1-F$ and $U(t)=F^{\leftarrow}(1-1/t)$. Then:
--
--   1. $\bar F$ is integrable on every half-line $(x,\infty)$;
--   2. for every $c>1$,
--   $$\lim_{n\to\infty}\frac{n\int_{cU(n)}^{\infty}\bar F(u)\,du}{U(n)}=0 .$$
--
--   Since $n\int_s^\infty\bar F=n\,\mathbb E[(X-s)^+]$, item 2 says that the expected total excess of $n$ observations over the level $cU(n)$ is negligible on the scale $U(n)$. This is the Gumbel-domain fact behind the paper's bound $\mu_{n,k}=kU(n)[1+o(1)]$ for the prophet value (Theorem 6.10, case $\gamma=0$). The paper uses that bound in Propositions 6.5 and 6.9 to show that $V^{dp}(n,k)$ and $V^{ce}(n,k)$ are at most $kU(n)[1+o(1)]$: combined with $\mu_{n,k}\le ks+n\mathbb E[(X-s)^+]$ at $s=cU(n)$, it gives $\limsup\mu_{n,k}/U(n)\le kc$ for every $c>1$.
--
--   The statement covers both a finite right end-point (where the integral eventually vanishes) and an infinite one (where $\bar F$ is rapidly varying).
--
--   **Formalization Note.** $\bar F$ is `tailF μ`, and "over $\mathbb R_+$" is `μ (Iio 0) = 0`.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, proofs of Proposition 6.5 (p. A16, PDF 35) and Proposition 6.9 (p. A20–A21, PDF 39–40): 'the CE policy cannot outperform the prophet, so V^ce(n,k) ≤ µ_{n,k}. By Theorem 6.10, µ_{n,k} = kU(n) + O(a(n)) = kU(n)[1 + o(1)]'; Theorem 6.10, p. 16 (PDF 16), case γ = 0.

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

theorem gumbel_tail_integral (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF 0)) :
    (∀ x : ℝ, IntegrableOn (tailF μ) (Ioi x)) ∧
      ∀ c : ℝ, 1 < c → Tendsto (fun n : ℕ => (n : ℝ) * (∫ u in Ioi (c * U μ n), tailF μ u) /
        U μ n) atTop (nhds 0) := by sorry

end MultiunitProphetEVT
