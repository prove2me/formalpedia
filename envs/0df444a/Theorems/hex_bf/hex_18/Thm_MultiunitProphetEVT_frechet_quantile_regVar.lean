-- Prove2me | Theorems.hex_bf.hex_18.Thm_MultiunitProphetEVT_frechet_quantile_regVar
-- name    : MultiunitProphetEVT.frechet_quantile_regVar
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:15:15.731484+00:00
-- url     : https://prove2.me/theorems/bf18356e-ba02-55af-beff-a8f5b1fe5567
-- title:
--   Fréchet domain: $U\in RV_\gamma$ and $U(t)\to\infty$
-- statement:
--   Let $F$ satisfy the extreme value condition with index $\gamma>0$, and let $U(t)=F^{\leftarrow}(1-1/t)$. Then $U(t)\to\infty$ as $t\to\infty$, and $U$ is regularly varying with index $\gamma$: for every $c>0$,
--
--   $$\lim_{t\to\infty}\frac{U(ct)}{U(t)}=c^{\gamma}.$$
--
--   This is Corollary 1.2.10 of de Haan and Ferreira, cited by the paper (p. 13) as "$U\in RV_\gamma$" in the proof of Proposition 6.3. It is the input that makes $U(n)$ the natural normalization of the value functions $V^{dp}(n,k)$ and $V^{ce}(n,k)$ in the Fréchet case.
--
--   **Formalization Note.** Both limits are along real $t\to\infty$; $U$ is `U μ`.
-- source:
--   L. de Haan and A. Ferreira, Extreme Value Theory: An Introduction, Springer, 2006, Corollary 1.2.10, p. 23 (with Lemma 1.2.9); cited in Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, proof of Proposition 6.3, p. 13 (PDF 13): 'U ∈ RV_γ'.

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

theorem frechet_quantile_regVar (μ : Measure ℝ) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 < γ)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    Tendsto (fun t : ℝ => U μ t) atTop atTop ∧
      ∀ c : ℝ, 0 < c → Tendsto (fun t : ℝ => U μ (c * t) / U μ t) atTop (nhds (c ^ γ)) := by sorry

end MultiunitProphetEVT
