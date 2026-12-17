-- Prove2me | Theorems.hex_4a.hex_d5.Thm_MultiunitProphetEVT_frechet_tail_integral
-- name    : MultiunitProphetEVT.frechet_tail_integral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:42:44.688504+00:00
-- url     : https://prove2.me/theorems/4ad580ad-48b0-5b69-a2bb-c2b0f6d8af7c
-- title:
--   Fréchet domain: Karamata asymptotics of $\int_t^\infty \bar F$
-- statement:
--   Let $F$ satisfy the extreme value condition with index $\gamma\in(0,1)$, and let $\bar F=1-F$ be its tail. Write
--
--   $$R(t)=\int_t^\infty \bar F(u)\,du .$$
--
--   Then:
--
--   1. $\bar F$ is integrable on every half-line $(x,\infty)$, so $R(x)$ is finite;
--   2. $R(x)>0$ for every $x$;
--   3. Karamata's asymptotics hold:
--   $$\lim_{t\to\infty}\frac{R(t)}{t\,\bar F(t)}=\frac{\gamma}{1-\gamma};$$
--   4. $R$ is regularly varying with index $1-1/\gamma$: for every $c>0$,
--   $$\lim_{t\to\infty}\frac{R(ct)}{R(t)}=c^{\,1-1/\gamma}.$$
--
--   Item 3 is equation (18) of the paper. It follows from $\bar F\in RV_{-1/\gamma}$ and Karamata's theorem, since $-1/\gamma<-1$. It is the input that turns the integral term of the CE recursion (Lemma 6.6) into the explicit drift $\frac1n\frac{\gamma}{1-\gamma}k^{1-\gamma}$ (eq. (19)). It also gives the finiteness of the mean in the Fréchet regime $\gamma<1$.
--
--   **Formalization Note.** $\bar F$ is `tailF μ` and $R(t)$ is `∫ u in Ioi t, tailF μ u`. All limits are along real $t\to\infty$.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, proof of Proposition 6.7, p. 15 (PDF 15), eq. (18): 'Since F̄ ∈ RV_{−1/γ}, Karamata's theorem gives ∫_t^∞ F̄(u)du = γ/(1−γ) t F̄(t)[1+o(1)]'; also proof of Proposition 6.3, p. 13 (PDF 13): 'By Karamata's theorem (see [26] Theorem B.1.5 by setting f(t) to be F̄(t)), R(t) ∼ γ/(1−γ) tF̄(t)', [26] = L. de Haan and A. Ferreira, Extreme Value Theory: An Introduction, Springer, 2006, Theorem B.1.5.

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

theorem frechet_tail_integral (μ : Measure ℝ) [IsProbabilityMeasure μ] (γ : ℝ)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    (∀ x : ℝ, IntegrableOn (tailF μ) (Ioi x)) ∧
      (∀ x : ℝ, 0 < ∫ u in Ioi x, tailF μ u) ∧
      Tendsto (fun x : ℝ => (∫ u in Ioi x, tailF μ u) / (x * tailF μ x)) atTop
        (nhds (γ / (1 - γ))) ∧
      ∀ c : ℝ, 0 < c → Tendsto (fun x : ℝ => (∫ u in Ioi (c * x), tailF μ u) /
        (∫ u in Ioi x, tailF μ u)) atTop (nhds (c ^ (1 - 1 / γ))) := by sorry

end MultiunitProphetEVT
