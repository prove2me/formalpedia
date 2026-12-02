-- Prove2me | Theorems.hex_9a.hex_a3.Thm_UnknownLoads_Coxian_poisson_fslln
-- name    : UnknownLoads.Coxian.poisson_fslln
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:25:21.64478+00:00
-- url     : https://prove2.me/theorems/9aa33ff2-2ddc-5ed0-9ac6-a6b385738744
-- title:
--   Functional SLLN for a unit-rate Poisson process: $\sup_{t\le T}|\mathcal N(nt)/n - t|\to 0$ a.s.
-- statement:
--   **Functional strong law of large numbers for the unit-rate Poisson process.**
--
--   Let $\mathcal N$ be a unit-rate Poisson process on a probability space $(\Omega,\mathcal F,\mathbb P)$: $\mathcal N(0)=0$, its paths are nondecreasing and right-continuous, its increments over disjoint intervals are independent, and $\mathcal N(t)-\mathcal N(s)$ is Poisson distributed with mean $t-s$. Then, almost surely, for every horizon $T$,
--
--   $$
--   \lim_{n\to\infty}\ \sup_{t\in[0,T]}\left|\frac{1}{n}\mathcal N(nt)-t\right| = 0 .
--   $$
--
--   This is the limit used in (24b)–(24c) of Proposition 16 in Goldsztajn, Borst and van Leeuwaarden: applied to every driving process $\mathcal N_{(\nu,i,j)}$ it gives (24c), and applied to $\mathcal N_{(0,0,0)}$ with the time change $t\mapsto \lambda t$ it gives (24b).
--
--   **Formalization Note** The process is the platform structure `BesbesZeevi.Parametric.PoissonProcess`; the exceptional null set does not depend on $T$ (the statement is $\forall^{\mathrm{a.e.}}\omega,\ \forall T$). For $T<0$ the interval is empty and the claim is trivial.
-- source:
--   Goldsztajn, Borst, van Leeuwaarden, Learning and balancing unknown loads in large-scale systems, arXiv:2012.10142v3, https://arxiv.org/abs/2012.10142v3, p. 41, proof of Proposition 16 ("the strong law of large numbers for the Poisson process"), limits (24b)-(24c)

import Mathlib
import Definitions.hex_96.hex_3f.Def_BesbesZeevi_Parametric_PoissonProcess
open MeasureTheory ProbabilityTheory Filter Topology

theorem UnknownLoads.Coxian.poisson_fslln {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (N : BesbesZeevi.Parametric.PoissonProcess Ω P) :
    ∀ᵐ ω ∂P, ∀ T : ℝ, TendstoUniformlyOn
      (fun (n : ℕ) (t : ℝ) => (N.count ((n : ℝ) * t) ω : ℝ) / n) (fun t => t) atTop
      (Set.Icc 0 T) := by sorry
