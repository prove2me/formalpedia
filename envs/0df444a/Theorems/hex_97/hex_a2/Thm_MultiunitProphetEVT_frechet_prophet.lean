-- Prove2me | Theorems.hex_97.hex_a2.Thm_MultiunitProphetEVT_frechet_prophet
-- name    : MultiunitProphetEVT.frechet_prophet
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:44:15.306901+00:00
-- url     : https://prove2.me/theorems/97a22f76-048d-58d6-94a3-c3e2d07ba236
-- title:
--   Fréchet prophet value: $\mu_{n,k}/U(n)\to\frac{\Gamma(k+1-\gamma)}{(1-\gamma)\Gamma(k)}$
-- statement:
--   Let $\mu$ be a probability law on $[0,\infty)$ with distribution function $F$ and tail $\bar F=1-F$. Suppose $F$ lies in the max-domain of attraction $D_\gamma$ of the Fréchet extreme-value law with index $\gamma\in(0,1)$. Write $U(n)=F^{\leftarrow}(1-1/n)$ for the high quantile, and let $\mu_{n,k}=\mathbb E\big[\sum_{j=0}^{k-1}X_{n-j:n}\big]$ be the prophet value: the expected sum of the $k$ largest of $n$ i.i.d. draws from $\mu$. Then for every integer $k\ge1$,
--
--   $$\lim_{n\to\infty}\frac{\mu_{n,k}}{U(n)}=\frac{\Gamma(k+1-\gamma)}{(1-\gamma)\,\Gamma(k)} .$$
--
--   This is the first line of Theorem 6.10 for laws supported on $[0,\infty)$, the model used throughout Sections 3 and 4. It supplies the oracle asymptotics in the Fréchet cases of Theorems 3.1 and 4.1.
--
--   **Formalization Note.** $\mu_{n,k}$ is `prophetVal μ n k`, the integral of the top-$k$ sum under the product law. The statement $\mu_{n,k}=c\,U(n)[1+o(1)]$ is written as the ratio limit; it is equivalent because $U(n)>0$ for large $n$.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, Theorem 6.10, first line (PDF p. 16), and Appendix C.9, proof of Theorem 6.10, Case 1 (PDF pp. 41-42).

import Mathlib
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_e0.hex_a3.Def_MultiunitProphetEVT_Prophet
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

/-- **Prophet value, Fréchet case** (Theorem 6.10, first line, for laws over `ℝ₊`). For
`F ∈ D_γ` with `γ ∈ (0, 1)` and `k ≥ 1`,
`µ_{n,k} / F←(1 − 1/n) → Γ(k + 1 − γ)/((1 − γ) Γ(k))`. -/
theorem frechet_prophet (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (γ : ℝ)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) (k : ℕ)
    (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => prophetVal μ n k / U μ n) atTop
      (nhds (Real.Gamma ((k : ℝ) + 1 - γ) / ((1 - γ) * Real.Gamma k))) := by sorry

end MultiunitProphetEVT
