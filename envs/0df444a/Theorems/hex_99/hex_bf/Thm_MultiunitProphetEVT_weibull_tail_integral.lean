-- Prove2me | Theorems.hex_99.hex_bf.Thm_MultiunitProphetEVT_weibull_tail_integral
-- name    : MultiunitProphetEVT.weibull_tail_integral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:48:24.246002+00:00
-- url     : https://prove2.me/theorems/99bf9bc3-40dd-5b25-a1b8-f60b2dd986fe
-- title:
--   Weibull domain: Karamata at the end-point, $\int_{x^*-s}^{x^*}\bar F\sim\frac{-\gamma}{1-\gamma}s\bar F(x^*-s)$
-- statement:
--   Let $F$ be a distribution over $\mathbb R_+$ satisfying the extreme value condition with index $\gamma<0$, with finite right end-point $x^*$, and let $\bar F=1-F$. Then $\bar F$ is integrable on every half-line $(x,\infty)$, and with $\tilde R(s)=\int_{x^*-s}^{\infty}\bar F(u)\,du=\int_0^s\bar F(x^*-v)\,dv$,
--
--   $$\lim_{s\downarrow0}\frac{\tilde R(s)}{s\,\bar F(x^*-s)}=\frac{-\gamma}{1-\gamma}.$$
--
--   This is Karamata's theorem at zero as used in the proofs of Propositions 6.4 and 6.8 (the display before (65), and (71)): it converts the expected excess over a level near the end-point into the tail probability at that level.
--
--   **Formalization Note.** $\bar F$ vanishes on $[x^*,\infty)$, so the integral over $(x^*-s,\infty)$ is the integral over $(x^*-s,x^*]$.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, Appendix C.3, proof of Proposition 6.4 (PDF p. 35): 'Karamata's theorem at zero gives R̃(s) ∼ (−γ/(1−γ)) s F̄(x*−s), s ↓ 0'; Appendix C.7, proof of Proposition 6.8 (PDF p. 39), display before (71).

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

theorem weibull_tail_integral (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (γ : ℝ)
    (hγ : γ < 0) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) (xs : ℝ)
    (hxs : IsRightEndpoint μ xs) :
    (∀ x : ℝ, IntegrableOn (tailF μ) (Ioi x)) ∧
      Tendsto (fun s : ℝ => (∫ u in Ioi (xs - s), tailF μ u) / (s * tailF μ (xs - s)))
        (nhdsWithin 0 (Ioi 0)) (nhds (-γ / (1 - γ))) := by sorry

end MultiunitProphetEVT
