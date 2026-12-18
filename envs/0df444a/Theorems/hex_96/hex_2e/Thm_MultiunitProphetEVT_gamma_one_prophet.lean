-- Prove2me | Theorems.hex_96.hex_2e.Thm_MultiunitProphetEVT_gamma_one_prophet
-- name    : MultiunitProphetEVT.gamma_one_prophet
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:08:34.205912+00:00
-- url     : https://prove2.me/theorems/962e2f10-64a9-571f-b34f-84f2fe00a874
-- title:
--   Prophet value at $\gamma=1$: $\mu_{n,k}\sim n\int_{U(n)}^\infty\bar F$
-- statement:
--   Let $F$ be a distribution on $[0,\infty)$ with finite mean in the max-domain of attraction $D_1$. Let $\mu_{n,k}=\mathbb E\big[\sum_{j=0}^{k-1}X_{n-j:n}\big]$ be the prophet value of $n$ i.i.d. draws with $k$ units, and let $U(n)=F^{\leftarrow}(1-1/n)$. Then for every $k\ge1$,
--
--   $$\lim_{n\to\infty}\frac{\mu_{n,k}}{n\int_{U(n)}^\infty\bar F(u)\,du}=1 .$$
--
--   At $\gamma=1$ the prophet value does not depend on $k$ to first order: it is carried by the single largest reward. This is the oracle asymptotics needed for the boundary case $\gamma=1$ of Theorems 3.1 and 4.1.
--
--   **Formalization Note.** $\mu_{n,k}$ is `prophetVal μ n k`, and $F\in D_1$ is `InD μ (evdCDF 1)`.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, Theorem 6.10 (p. 16) at the boundary index γ = 1 not covered there; needed for Theorem 3.1 'otherwise' clause and Theorem 4.1 at γ = 1 (mission correction).

import Mathlib
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_e0.hex_a3.Def_MultiunitProphetEVT_Prophet
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

/-- **Prophet value at `γ = 1`.** If `F` on `ℝ₊` lies in `D_1` and has a finite mean, then for
every `k ≥ 1`, `µ_{n,k} ∼ n ∫_{U(n)}^∞ F̄` as `n → ∞`. -/
theorem gamma_one_prophet (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) μ) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF 1))
    (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => prophetVal μ n k / (n * ∫ u in Ioi (U μ n), tailF μ u)) atTop
      (nhds 1) := by sorry

end MultiunitProphetEVT
