-- Prove2me | Theorems.hex_d6.hex_30.Thm_MultiunitProphetEVT_frechet_tail_regVar
-- name    : MultiunitProphetEVT.frechet_tail_regVar
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:22:58.242096+00:00
-- url     : https://prove2.me/theorems/d630ff37-07cb-547a-b3fc-4ecf80a60e19
-- title:
--   Fréchet domain: $\bar F>0$ and $\bar F\in RV_{-1/\gamma}$
-- statement:
--   Let $F$ satisfy the extreme value condition with index $\gamma>0$ (Fréchet case), and let $\bar F=1-F$ be its tail. Then $F$ has an infinite right end-point, i.e. $\bar F(x)>0$ for every $x$, and the tail is regularly varying with index $-1/\gamma$: for every $c>0$,
--
--   $$\lim_{x\to\infty}\frac{\bar F(cx)}{\bar F(x)}=c^{-1/\gamma}.$$
--
--   This is the Fréchet part of de Haan and Ferreira's Theorem 1.2.1, cited by the paper (p. 13) as "$\bar F\in RV_{-1/\gamma}$" in the proofs of Propositions 6.3 and 6.7. Combined with Karamata's theorem it gives the asymptotics $\int_t^\infty\bar F(u)\,du\sim\frac{\gamma}{1-\gamma}t\bar F(t)$ of the tail integral that drives both value-function recursions.
--
--   **Formalization Note.** $\bar F$ is `tailF μ`; the limit is along real $x\to\infty$.
-- source:
--   L. de Haan and A. Ferreira, Extreme Value Theory: An Introduction, Springer, 2006, Theorem 1.2.1(1), p. 19; cited in Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, proof of Proposition 6.3, p. 13 (PDF 13): 'F̄ ∈ RV_{−1/γ}', and proof of Proposition 6.7, p. 15 (PDF 15).

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

theorem frechet_tail_regVar (μ : Measure ℝ) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 < γ)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    (∀ x : ℝ, 0 < tailF μ x) ∧
      ∀ c : ℝ, 0 < c → Tendsto (fun x : ℝ => tailF μ (c * x) / tailF μ x) atTop
        (nhds (c ^ (-1 / γ))) := by sorry

end MultiunitProphetEVT
