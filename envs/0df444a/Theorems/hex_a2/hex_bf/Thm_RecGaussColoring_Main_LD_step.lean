-- Prove2me | Theorems.hex_a2.hex_bf.Thm_RecGaussColoring_Main_LD_step
-- name    : RecGaussColoring.Main.LD.step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:59:22.779133+00:00
-- url     : https://prove2.me/theorems/a2bfb7a7-9277-532e-b615-04dccc78995b
-- title:
--   Cover composition at a fixed scale (quantitative Lemma 2.5)
-- statement:
--   This is a single-instance, fully quantitative form of the cover-composition lemma (Lemma 2.5): one fixed scale $t$, with all error terms bounded by a single parameter $\xi$.
--
--   Let $\gamma$ be a standard Gaussian vector in $\mathbb R^d$, $X\subset\mathbb R^d$ a finite family and, for each $x\in X$, $Y_x\subset\mathbb R^d$ finite. Let $c>0$, $t\ge 1$, $8\log2\le t$, $1/t\le\xi\le\tfrac12$, and put $\sigma=\xi^{1/4}$, $\varepsilon=\varepsilon(t)=2\log(K_ct)/t^2$ with $K_c=2\sqrt{2\pi}(3(1+c)+1)(B+1)$. Assume $\lambda\le B$, $|U|\le B$, $(2B+1)\sigma^3\le1$, $\sigma^3(1+B)\le\tfrac18$, $\sigma\le1$, $\omega(c,B,\sigma,\varepsilon)\le\tfrac12$ and $1+2\log(K_ct)\le c_1t/(3(1+c))$ where $c_1=9(1+c)/(B^2+1)$. Assume the data of Lemma 2.5:
--
--   1. $0\le E$, $0\le\lambda\le\sqrt E$, $U^2\ge 1/(1+c)$;
--   2. $X$ is a $(\lambda t-e_X,e^{-f_X})$-cover, $\|x\|\le1$ on $X$, $\log|X|\le \tfrac E2t^2+\ell_X$;
--   3. for every $x\in X$: $Y_x\perp x$, $Y_x$ is a $(\sqrt3t-e_Y,e^{-f_Y})$-cover, $\|y\|\le U+n_Y$ on $Y_x$, $\log|Y_x|\le\tfrac{3(1+c)}2t^2+\ell_Y$;
--   4. $e_X\le\xi t$, $e_Y<\xi t$, $f_X,\ell_X,f_Y,\ell_Y\le\xi t^2$, $n_Y\le\xi$.
--
--   Then, with $V=V(c,B,\sigma,\xi,\varepsilon,E-\lambda^2,U^2-1/(1+c))$ from definition `RecGaussColoring_Main_LD_Params`,
--   $$\Pr\Big[\exists x\in X,\ y\in Y_x:\ \langle\gamma,x\rangle\ge \lambda t-\xi t,\ \ \langle\gamma,y\rangle\ge(\sqrt3-\xi)t-Vt\Big]\ \ge\ e^{-(\xi t^2+\log 2)}.$$
--
--   Letting $\xi\to0$ along a sequence of instances recovers Lemma 2.5, because $V\to\sqrt{(E-\lambda^2)(U^2-1/(1+c))}$.
-- source:
--   Ijay Narang, Yukai Tang, STOC 2027 submission #295, proof of Lemma 2.5, pp. 8-11, union bound (2.4) with (2.10). https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/295.pdf

import Definitions.hex_30.hex_00.Def_RecGaussColoring_Main_LD_Params

open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace RecGaussColoring.Main.LD

theorem step {d : ℕ} (X : Finset (Space d)) (Y : Space d → Finset (Space d))
    (c t ξ lam E U B eX fX lX eY fY nY lY : ℝ)
    (hc : 0 < c) (ht1 : 1 ≤ t) (hξt : 1/t ≤ ξ) (hξh : ξ ≤ 1/2)
    (hlamB : lam ≤ B) (hUB : |U| ≤ B)
    (hs1 : (2*B+1) * (Real.sqrt (Real.sqrt ξ))^3 ≤ 1)
    (hs2 : (Real.sqrt (Real.sqrt ξ))^3 * (1+B) ≤ 1/8)
    (hs3 : Real.sqrt (Real.sqrt ξ) ≤ 1)
    (hom : om c B (Real.sqrt (Real.sqrt ξ)) (epsF c B t) ≤ 1/2)
    (hKt : 1 + 2 * Real.log (Kc c B * t) ≤ c1 c B * t / (3*(1+c)))
    (ht8 : 8 * Real.log 2 ≤ t)
    (hE0 : 0 ≤ E) (hlam0 : 0 ≤ lam) (hlamE : lam ≤ Real.sqrt E) (hU : 1/(1+c) ≤ U^2)
    (hXc : IsCover X (lam*t - eX) (Real.exp (-fX))) (hXn : ∀ x ∈ X, ‖x‖ ≤ 1)
    (hXcard : Real.log (X.card : ℝ) ≤ E/2*t^2 + lX)
    (hYall : ∀ x ∈ X, (∀ y ∈ Y x, ⟪y,x⟫ = 0) ∧
        IsCover (Y x) (Real.sqrt 3*t - eY) (Real.exp (-fY)) ∧
        (∀ y ∈ Y x, ‖y‖ ≤ U + nY) ∧ Real.log ((Y x).card : ℝ) ≤ 3*(1+c)/2*t^2 + lY)
    (heX : eX ≤ ξ*t) (hfX : fX ≤ ξ*t^2) (hlX : lX ≤ ξ*t^2) (heY : eY < ξ*t)
    (hfY : fY ≤ ξ*t^2) (hnY : nY ≤ ξ) (hlY : lY ≤ ξ*t^2) :
    Real.exp (-(ξ*t^2 + Real.log 2)) ≤ gaussProb {g : Space d | ∃ x ∈ X, ∃ y ∈ Y x,
      lam*t - ξ*t ≤ ⟪g, x⟫ ∧ (Real.sqrt 3 - ξ)*t -
        VV c B (Real.sqrt (Real.sqrt ξ)) ξ (epsF c B t) (E - lam^2) (U^2 - 1/(1+c)) * t
          ≤ ⟪g, y⟫} := by sorry

end RecGaussColoring.Main.LD
