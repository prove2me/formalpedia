-- Prove2me | Theorems.hex_c1.hex_bc.Thm_KLP2012_refraction_value
-- name    : KLP2012.refraction_value
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T18:37:10.272195+00:00
-- url     : https://prove2.me/theorems/c1bc1b58-a0e6-5d05-a950-ebe9f313088c
-- title:
--   Equation (8) and (10): scale-function value of a refraction strategy
-- statement:
--   Let $X$ be a spectrally negative Lévy process with no monotone paths, Gaussian coefficient $\sigma$, and Lévy measure $\nu$ on positive jump magnitudes, with Laplace exponent $\psi$.Let $\delta>0$. If $X$ has bounded-variation paths, assume $\delta<c$, where $c=\gamma+\int_0^1z\nu(dz)$ is its bounded-variation drift. The filtration is completed and right-continuous.Fix discount rate $q>0$.Let $W=W^{(q)}$ be the $q$-scale function of $X$, and let $\mathbb W^{(q)}$ be the $q$-scale function of $Y_t=X_t-\delta t$. Put $\Phi(q)=\sup\{\lambda\ge0:\psi(\lambda)=q\}$ and $\varphi(q)=\inf\{\lambda\ge0:\psi(\lambda)-\delta\lambda=q\}$.For threshold $b\ge0$, the refraction strategy pays at rate $\delta$ when its controlled reserve is above $b$ and zero when it is at or below $b$. Its reserve solves $dU_t=dX_t-\delta{\bf1}_{\{U_t>b\}}dt$. The existence and uniqueness of this strong solution under the standing condition is established in Kyprianou and Loeffen (2010), *Refracted Lévy processes*.Define $$h(b)=\varphi(q)e^{\varphi(q)b}\int_b^\infty e^{-\varphi(q)y}W^{(q)\prime}(y)\,dy=\varphi(q)\int_0^\infty e^{-\varphi(q)u}W^{(q)\prime}(u+b)\,du.$$ The value of refraction at level $b$ is $$v_b(x)=-\delta\int_0^{x-b}\mathbb W^{(q)}(y)\,dy+\frac{W^{(q)}(x)+\delta\int_b^x\mathbb W^{(q)}(x-y)W^{(q)\prime}(y)\,dy}{h(b)},\quad x\ge0,$$ and $v_b(x)=W^{(q)}(x)/h(b)$ for $x\le b$.
-- source:
--   A. E. Kyprianou, R. Loeffen and J.-L. Pérez (2012), Optimal control with absolutely continuous strategies for spectrally negative Lévy processes, Journal of Applied Probability 49(1), 150–166, DOI:10.1239/jap/1331216839. Published paper: https://people.bath.ac.uk/ak257/KLP12.pdf. TeX preprint v1 (13 August 2010): https://arxiv.org/abs/1008.2363. pp. 156. The scale-function valuation is cited in this paper from Equation (10.25) of Kyprianou and Loeffen (2010). The mission proves the bridge from the project's strategy-value definition.

import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem KLP2012.refraction_value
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
    (b : ℝ) (hb : 0 ≤ b) (hpos : 0 < hFunction Wtilde W q δ φ b)
    (U : ℝ → ℝ≥0 → Ω → ℝ) (hU : RefractionFamily X δ b U) :
    (∀ x ≥ (0 : ℝ),
        strategyValue X q x δ (refractionRate b δ (U x)) =
          refractionValue Wtilde W q δ φ b x) ∧
      (∀ x ≥ (0 : ℝ), x ≤ b →
        refractionValue Wtilde W q δ φ b x =
          W x / hFunction Wtilde W q δ φ b) := by sorry
