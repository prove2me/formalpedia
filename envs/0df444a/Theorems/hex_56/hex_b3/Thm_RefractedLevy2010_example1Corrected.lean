-- Prove2me | Theorems.hex_56.hex_b3.Thm_RefractedLevy2010_example1Corrected
-- name    : RefractedLevy2010.example1Corrected
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:07:43.999318+00:00
-- url     : https://prove2.me/theorems/56b304f4-c5bf-5084-84b0-38ff9bca826f
-- title:
--   Example 1: stable process with linear drift (corrected convolution sign)
-- statement:
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. For real $x,b$, let $U$ be an adapted càdlàg solution, jointly measurable in time and outcome, of
--
--   $$
--   U_t=x+X_t-\delta\int_0^t{\bf1}_{\{U_s>b\}}\,ds,\quad t\ge0,
--   $$
--
--    holding simultaneously for all times almost surely. Suppose $1<\alpha<2$, $c>\delta$, $\psi(\theta)=\theta^\alpha+c\theta$ for every $\theta\ge0$, and $x,b\ge0$. Put $E_\beta(z)=\sum_{n=0}^\infty z^n/\Gamma(\beta n+1)$ for $\beta=\alpha-1$. The defining series converges at every real $z$. The zero-scale functions of $X$ and its shifted exponent are respectively $(1-E_\beta(-ct^\beta))/c$ and $(1-E_\beta(-(c-\delta)t^\beta))/(c-\delta)$ for $t\ge0$, extended by zero below zero. With $G(t)=1-E_\beta(-(c-\delta)t^\beta)$ for $t\ge0$ and zero for $t<0$,
--
--   $$
--   P(T_0^-<\infty)=1-\frac{c-\delta}{c-\delta+\delta E_\beta(-cb^\beta)}\left[1-E_\beta(-cx^\beta)+\frac{c\delta\beta}{c-\delta}\int_b^xG(x-y)E_\beta'(-cy^\beta)y^{\beta-1}\,dy\right].
--   $$
--
--    Here $T_0^-$ is the first strict negative entrance time. The plus sign inside the brackets follows by differentiating the displayed scale function: its two minus signs cancel.
-- source:
--   Kyprianou and Loeffen (2010), Refracted Lévy processes, Ann. Inst. H. Poincaré Probab. Statist. 46(1), 24–44, DOI:10.1214/08-AIHP307, https://numdam.org/item/10.1214/08-AIHP307.pdf, pp. 41. The printed integral coefficient omits c/(c−δ); substitution of the two displayed scale functions into Theorem 5(ii) yields the corrected coefficient.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem RefractedLevy2010.example1Corrected
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (α c : ℝ) (hα : 1 < α) (hα2 : α < 2) (hc : δ < c)
    (hψ : ∀ θ ≥ (0 : ℝ), X.ψ θ = Real.rpow θ α + c*θ)
    (hx : 0 ≤ x) (hb : 0 ≤ b) :
    (∀ y : ℝ, Summable
      (fun n : ℕ => y^n / Real.Gamma ((α-1)*(n : ℝ)+1))) ∧
    IsScaleFunction X 0 (stableScale α c) ∧
    IsScale (fun θ => X.ψ θ - δ*θ) 0 (stableScale α (c-δ)) ∧
    exitValue P 0 (lower U 0) Set.univ =
      1 - (c-δ)/(c-δ+δ*mittagLeffler (α-1) (-c*Real.rpow b (α-1))) *
        (1-mittagLeffler (α-1) (-c*Real.rpow x (α-1)) +
          c*δ*(α-1)/(c-δ) * (∫ y in b..x,
            (if 0 ≤ x-y then
              1-mittagLeffler (α-1) (-(c-δ)*Real.rpow (x-y) (α-1)) else 0) *
            deriv (mittagLeffler (α-1)) (-c*Real.rpow y (α-1)) *
              Real.rpow y (α-2))) := by sorry
