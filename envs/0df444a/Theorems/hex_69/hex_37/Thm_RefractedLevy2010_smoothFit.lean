-- Prove2me | Theorems.hex_69.hex_37.Thm_RefractedLevy2010_smoothFit
-- name    : RefractedLevy2010.smoothFit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T13:01:41.263592+00:00
-- url     : https://prove2.me/theorems/6937a3ce-08f4-54d0-bd0c-bb79c62aed8e
-- title:
--   Section 10: smooth pasting at the refraction threshold
-- statement:
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. Let $q>0$. Let $W$ and $V$ be the $q$-scale functions of $X$ and of the drift-shifted exponent $\psi(\theta)-\delta\theta$, respectively. Write $r=\varphi(q)$ for the greatest nonnegative root of $\psi(\theta)-\delta\theta=q$. Let $b>0$ and suppose both scale functions are continuously differentiable on $(0,\infty)$. Define
--
--   $$
--   w(x,y)=W(x-y)+\delta\int_b^x V(x-z)W'(z-y)\,dz,\qquad k(x,y)=\begin{cases}V(x-y)&y\ge b,\\ w(x,y)&y<b.\end{cases}
--   $$
--
--    All finite interval integrals are oriented; the convolution is zero when $x<b$ since $V$ vanishes on negative arguments. Define $L_r(f)=\int_b^\infty e^{-rz}f(z)\,dz$. Let $D(x)=\delta(1-Z_V(x-b))/q+w(x,0)/(re^{rb}L_r(W'))$, where $Z_V(t)=1+q\int_0^tV(y)\,dy$. Then $D$ is differentiable at $b$ if and only if $X$ has unbounded variation or $re^{rb}L_r(W')=W'(b)$.
-- source:
--   Kyprianou and Loeffen (2010), Refracted Lévy processes, Ann. Inst. H. Poincaré Probab. Statist. 46(1), 24–44, DOI:10.1214/08-AIHP307, https://numdam.org/item/10.1214/08-AIHP307.pdf, pp. 41.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem RefractedLevy2010.smoothFit
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (r : ℝ) (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (b : ℝ) (hb : 0 < b)
    (hWreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hVreg : ContDiffOn ℝ 1 V (Ioi 0)) :
    DifferentiableAt ℝ (dividendFormula W V q δ b r) b ↔
      ¬ X.BoundedVariation ∨ r * Real.exp (r*b) * tailLaplace (deriv W) r b = deriv W b := by sorry
