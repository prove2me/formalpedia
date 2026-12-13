-- Prove2me | Theorems.hex_6b.hex_0f.Thm_KLP2012_lemma6
-- name    : KLP2012.lemma6
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T18:41:11.708195+00:00
-- url     : https://prove2.me/theorems/6b0f51af-fdd3-5f46-8bc9-d790ba70c11b
-- title:
--   Lemma 6: equivalence between the HJB inequality and the derivative condition
-- statement:
--   Let $X$ be a spectrally negative Lévy process with no monotone paths, Gaussian coefficient $\sigma$, and Lévy measure $\nu$ on positive jump magnitudes, with Laplace exponent $\psi$.Let $\delta>0$. If $X$ has bounded-variation paths, assume $\delta<c$, where $c=\gamma+\int_0^1z\nu(dz)$ is its bounded-variation drift. The filtration is completed and right-continuous.Fix discount rate $q>0$.Assume the Lévy measure has a completely monotone density on $(0,\infty)$.Let $W=W^{(q)}$ be the $q$-scale function of $X$, and let $\mathbb W^{(q)}$ be the $q$-scale function of $Y_t=X_t-\delta t$. Put $\Phi(q)=\sup\{\lambda\ge0:\psi(\lambda)=q\}$ and $\varphi(q)=\inf\{\lambda\ge0:\psi(\lambda)-\delta\lambda=q\}$.The generator is $$\Gamma f(x)=\gamma f'(x)+\frac{\sigma^2}{2}f''(x)+\int_{(0,\infty)}[f(x-z)-f(x)+f'(x)z{\bf1}_{\{0<z\le1\}}]\,\nu(dz).$$ A function is sufficiently smooth when it is $C^1(0,\infty)$ for bounded variation $X$ and $C^2(0,\infty)$ for unbounded variation $X$.Define $$h(b)=\varphi(q)e^{\varphi(q)b}\int_b^\infty e^{-\varphi(q)y}W^{(q)\prime}(y)\,dy=\varphi(q)\int_0^\infty e^{-\varphi(q)u}W^{(q)\prime}(u+b)\,du.$$ The value of refraction at level $b$ is $$v_b(x)=-\delta\int_0^{x-b}\mathbb W^{(q)}(y)\,dy+\frac{W^{(q)}(x)+\delta\int_b^x\mathbb W^{(q)}(x-y)W^{(q)\prime}(y)\,dy}{h(b)},\quad x\ge0,$$ and $v_b(x)=W^{(q)}(x)/h(b)$ for $x\le b$. The candidate satisfies $$ (\Gamma-q)v_{b^*}(x)=0,\quad 0<x\le b^*,$$ and $$ (\Gamma-q)v_{b^*}(x)-\delta v_{b^*}'(x)+\delta=0,\quad x>b^*.$$ Consequently the verification inequality is equivalent to $$v_{b^*}'(x)\ge1\ (0<x\le b^*),\qquad v_{b^*}'(x)\le1\ (x>b^*).$$
-- source:
--   A. E. Kyprianou, R. Loeffen and J.-L. Pérez (2012), Optimal control with absolutely continuous strategies for spectrally negative Lévy processes, Journal of Applied Probability 49(1), 150–166, DOI:10.1239/jap/1331216839. Published paper: https://people.bath.ac.uk/ak257/KLP12.pdf. TeX preprint v1 (13 August 2010): https://arxiv.org/abs/1008.2363. pp. 158–159.

import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem KLP2012.lemma6
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (Wtilde : ℝ → ℝ)
    (hWtilde : IsScale (fun θ => X.ψ θ - δ*θ) q Wtilde)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (hcm : CompletelyMonotoneDensity X)
    (a : ℝ) (ha : IsGreatest (aMinimizers W) a)
    (b : ℝ) (hb : IsGreatest (bMinimizers Wtilde W q δ φ) b) :
    generatorIdentities X q δ b (refractionValue Wtilde W q δ φ b) ∧
      (generatorHJB X q δ (refractionValue Wtilde W q δ φ b) ↔
        derivativeCondition b (refractionValue Wtilde W q δ φ b)) := by sorry
