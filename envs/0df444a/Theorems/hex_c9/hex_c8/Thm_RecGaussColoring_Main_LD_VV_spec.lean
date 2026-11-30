-- Prove2me | Theorems.hex_c9.hex_c8.Thm_RecGaussColoring_Main_LD_VV_spec
-- name    : RecGaussColoring.Main.LD.VV_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:59:16.966403+00:00
-- url     : https://prove2.me/theorems/c9c8bfaf-7e76-508c-8067-f8c3d9a3d201
-- title:
--   Explicit threshold loss for Lemma 2.5
-- statement:
--   This is the numerical choice of the threshold loss in the proof of the cover-composition lemma (Lemma 2.5): the explicit value $V$ of definition `RecGaussColoring_Main_LD_Params` satisfies the requirement of the inner lower-tail estimate.
--
--   Let $c>0$, $B\ge0$, $0<\sigma\le1$, $\xi=\sigma^4$, $\varepsilon\ge0$, $|U|\le B$, $U^2\ge1/(1+c)$ and $D\ge0$, and assume $\omega(c,B,\sigma,\varepsilon)\le\tfrac12$. With $\bar u=\sqrt{U^2+\sigma}$, $\varsigma=(\sqrt3-\xi)/\bar u$, $R=\tfrac{3(1+c)}2+\xi$, $G=2R-\varsigma^2$, $K_0=\sqrt{2RG/\varsigma^2-\varepsilon}$, $W=U^2-1/(1+c)$ and
--   $$V=\frac{(\sqrt D+\sqrt\sigma+\sqrt{2\xi})\,(\sqrt W+\sqrt{\sigma+(6+4c)\xi})}{1-\omega},$$
--   one has
--   $$\big(\sqrt{D+\sigma}+\sqrt{2\xi}\big)\,\frac{G}{\varsigma}\ \le\ \frac{V}{\bar u}\,\big(K_0-\sqrt{2\xi}\big).$$
--
--   Since $V\to\sqrt{DW}$ as $\sigma,\varepsilon\to0$, this produces the threshold $(\sqrt3-\sqrt{(E-\lambda^2)(U^2-1/(1+c))})t-o(t)$ of Lemma 2.5.
-- source:
--   Ijay Narang, Yukai Tang, STOC 2027 submission #295, proof of Lemma 2.5, pp. 8-11, choice of the threshold loss in (2.10). https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/295.pdf

import Definitions.hex_30.hex_00.Def_RecGaussColoring_Main_LD_Params

open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace RecGaussColoring.Main.LD

theorem VV_spec {c ξ σ ε U B D : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hξ : ξ = σ^4) (hε0 : 0 ≤ ε) (hUB : |U| ≤ B) (hU : 1/(1+c) ≤ U^2) (hD : 0 ≤ D)
    (hω : om c B σ ε ≤ 1/2) :
    (Real.sqrt (D+σ) + Real.sqrt (2*ξ)) * (GG c ξ (uu U σ) / vs ξ (uu U σ)) ≤
      VV c B σ ξ ε D (U^2 - 1/(1+c)) / uu U σ *
        (K0 c ξ (uu U σ) ε - Real.sqrt (2*ξ)) := by sorry

end RecGaussColoring.Main.LD
