-- Prove2me | Theorems.hex_84.hex_2b.Thm_MultiunitProphetEVT_weibull_tail_regVar
-- name    : MultiunitProphetEVT.weibull_tail_regVar
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:49:07.742768+00:00
-- url     : https://prove2.me/theorems/842b7741-bb5d-5141-acc2-6ef80eff6cd7
-- title:
--   Weibull domain: $\bar F(x^*-s)$ is regularly varying at $0$ with index $-1/\gamma$
-- statement:
--   Let $F$ be a distribution over $\mathbb R_+$ satisfying the extreme value condition with index $\gamma<0$, with finite right end-point $x^*$, and let $\bar F=1-F$. Then:
--
--   1. $\bar F(x^*-s)>0$ for every $s>0$;
--   2. $s\mapsto\bar F(x^*-s)$ is regularly varying at $0$ with index $-1/\gamma>0$: for every $c>0$,
--   $$\lim_{s\downarrow0}\frac{\bar F(x^*-cs)}{\bar F(x^*-s)}=c^{-1/\gamma}.$$
--
--   The paper uses this in the proofs of Propositions 6.4 and 6.8 ("$s\mapsto\bar F(x^*-s)$ is regularly varying at zero with index $-1/\gamma$") as the input of Karamata's theorem at zero.
--
--   **Formalization Note.** $\bar F$ is `tailF μ`; the limit $s\downarrow0$ is along `nhdsWithin 0 (Ioi 0)`.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, Appendix C.3, proof of Proposition 6.4 (PDF p. 35): 'since F̄ ∈ RV_{−1/γ}, see [26, Theorem 1.2.1 and Corollary 1.2.10]' and 'Since s ↦ F̄(x* − s) is regularly varying at zero with index −1/γ'.

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

theorem weibull_tail_regVar (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (γ : ℝ)
    (hγ : γ < 0) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) (xs : ℝ)
    (hxs : IsRightEndpoint μ xs) :
    (∀ s : ℝ, 0 < s → 0 < tailF μ (xs - s)) ∧
      ∀ c : ℝ, 0 < c → Tendsto (fun s : ℝ => tailF μ (xs - c * s) / tailF μ (xs - s))
        (nhdsWithin 0 (Ioi 0)) (nhds (c ^ (-1 / γ))) := by sorry

end MultiunitProphetEVT
