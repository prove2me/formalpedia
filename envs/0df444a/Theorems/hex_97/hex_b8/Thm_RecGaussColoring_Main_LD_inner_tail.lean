-- Prove2me | Theorems.hex_97.hex_b8.Thm_RecGaussColoring_Main_LD_inner_tail
-- name    : RecGaussColoring.Main.LD.inner_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:59:16.62293+00:00
-- url     : https://prove2.me/theorems/97b81bf5-ae72-5707-b336-0342b40007dc
-- title:
--   Inner lower-tail estimate (2.10) for Lemma 2.5
-- statement:
--   This is the inner lower-tail estimate (2.10) in the proof of the cover-composition lemma, in explicit non-asymptotic form.
--
--   Let $\gamma$ be a standard Gaussian vector in $\mathbb R^d$ and let $Y\subset\mathbb R^d$ be a finite family. Fix reals $c>0$, $t>0$, $0<\xi\le 1$, $\sigma>0$, $\varepsilon\ge0$, $U,B,V,D$ with $|U|\le B$, $U^2\ge 1/(1+c)$, $D\ge0$, $V>0$, and error terms $e_Y,f_Y,n_Y,\ell_Y$. Write $\bar u=\sqrt{U^2+\sigma}$, $\varsigma=(\sqrt3-\xi)/\bar u$, $R=\tfrac{3(1+c)}2+\xi$, $G=2R-\varsigma^2$, $\tau=2R/\varsigma$ and $K_0=\sqrt{2RG/\varsigma^2-\varepsilon}$ (definition `RecGaussColoring_Main_LD_Params`). Assume
--
--   1. $Y$ is a $(\sqrt3\,t-e_Y,\ e^{-f_Y})$-cover, i.e. $\Pr[\exists y\in Y:\langle\gamma,y\rangle\ge \sqrt3t-e_Y]\ge e^{-f_Y}$;
--   2. $\|y\|\le U+n_Y$ for all $y\in Y$, and $\log|Y|\le \tfrac{3(1+c)}2t^2+\ell_Y$;
--   3. $e_Y<\xi t$, $f_Y\le\xi t^2$, $n_Y\le \xi$, $\ell_Y\le \xi t^2$, and $2B\xi+\xi^2\le\sigma$;
--   4. $K_0t\ge1$ and $2\log\!\big(2\sqrt{2\pi}\,\tau t\big)\le\varepsilon t^2$;
--   5. $\big(\sqrt{D+\sigma}+\sqrt{2\xi}\big)\,G/\varsigma\ \le\ (V/\bar u)\,\big(K_0-\sqrt{2\xi}\big)$.
--
--   Then
--   $$\Pr\Big[\forall y\in Y:\ \langle\gamma,y\rangle\le(\sqrt3-\xi)t-Vt\Big]\ \le\ \exp\!\Big(-\frac{(D+\sigma)t^2}{2}\Big).$$
--
--   In the paper this is the application of Lemma 2.4 (lower tail of a Gaussian maximum) to the family $Y_x$ that yields (2.10); combined with independence of $\langle\gamma,x\rangle$ and $\{\langle\gamma,y\rangle\}_{y\perp x}$ and a union bound over $X$ it gives Lemma 2.5.
-- source:
--   Ijay Narang, Yukai Tang, STOC 2027 submission #295, proof of Lemma 2.5, pp. 8-11, inequality (2.10) via Lemma 2.4. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/295.pdf

import Definitions.hex_30.hex_00.Def_RecGaussColoring_Main_LD_Params

open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace RecGaussColoring.Main.LD

theorem inner_tail {d : ℕ} (Yx : Finset (Space d)) (c t ξ σ ε U B V nY lY D : ℝ)
    (hc : 0 < c) (ht : 0 < t) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ0 : 0 < σ)
    (hUB : |U| ≤ B) (hU : 1/(1+c) ≤ U^2) (hD : 0 ≤ D)
    (eY fY : ℝ) (hcov : IsCover Yx (Real.sqrt 3*t - eY) (Real.exp (-fY)))
    (heY : eY < ξ*t) (hfY : fY ≤ ξ*t^2)
    (hcovs : ∀ y ∈ Yx, ‖y‖ ≤ U + nY) (hcard : Real.log (Yx.card:ℝ) ≤ 3*(1+c)/2*t^2 + lY)
    (hnY : nY ≤ ξ) (hlY : lY ≤ ξ*t^2)
    (hn1 : 2*B*ξ + ξ^2 ≤ σ) (hε0 : 0 ≤ ε)
    (hK : 1 ≤ K0 c ξ (uu U σ) ε * t)
    (hε : 2 * Real.log (2*Real.sqrt (2*Real.pi) * (tau c ξ (uu U σ) * t)) ≤ ε * t^2)
    (hVpos : 0 < V)
    (hV : (Real.sqrt (D+σ) + Real.sqrt (2*ξ)) * (GG c ξ (uu U σ) / vs ξ (uu U σ)) ≤
      V / uu U σ * (K0 c ξ (uu U σ) ε - Real.sqrt (2*ξ))) :
    gaussProb {g : Space d | ∀ y ∈ Yx, ⟪g, y⟫ ≤ (Real.sqrt 3 - ξ)*t - V*t} ≤
      Real.exp (-((D+σ)*t^2)/2) := by sorry

end RecGaussColoring.Main.LD
