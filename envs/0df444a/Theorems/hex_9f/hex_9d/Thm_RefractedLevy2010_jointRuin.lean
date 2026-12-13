-- Prove2me | Theorems.hex_9f.hex_9d.Thm_RefractedLevy2010_jointRuin
-- name    : RefractedLevy2010.jointRuin
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T13:01:52.986526+00:00
-- url     : https://prove2.me/theorems/9f9dc6f4-5497-569f-a33b-4c9be5695eae
-- title:
--   Section 10: joint overshoot and undershoot at ruin
-- statement:
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. For real $x,b$, let $U$ be an adapted càdlàg solution, jointly measurable in time and outcome, of
--
--   $$
--   U_t=x+X_t-\delta\int_0^t{\bf1}_{\{U_s>b\}}\,ds,\quad t\ge0,
--   $$
--
--    holding simultaneously for all times almost surely. Let $W,V$ be the zero-scale functions, $x,b\ge0$, and assume $X_1$ is integrable with mean greater than $\delta$. Write $T_a^+=\inf\{t>0:U_t>a\}$ and $T_0^-=\inf\{t>0:U_t<0\}$, with infinite infimum for an empty set. Discounted exit expectations have zero contribution from infinite times. Define
--
--   $$
--   w(x,y)=W(x-y)+\delta\int_b^x V(x-z)W'(z-y)\,dz,\qquad k(x,y)=\begin{cases}V(x-y)&y\ge b,\\ w(x,y)&y<b.\end{cases}
--   $$
--
--    All finite interval integrals are oriented; the convolution is zero when $x<b$ since $V$ vanishes on negative arguments. For Borel sets $A\subset(-\infty,0)$ and $B\subset[0,\infty)$,
--
--   $$
--   P(T_0^-<\infty,\ U_{T_0^-}\in A,\ U_{T_0^--}\in B)=\int_B\nu(\{z:y+z\in A\})\left[w(x,0)\frac{1-\delta W(b-y)}{1-\delta W(b)}-k(x,y)\right]dy.
--   $$
--
--    The integral is interpreted as an extended nonnegative integral, using the positive part of the displayed density.
-- source:
--   Kyprianou and Loeffen (2010), Refracted Lévy processes, Ann. Inst. H. Poincaré Probab. Statist. 46(1), 24–44, DOI:10.1214/08-AIHP307, https://numdam.org/item/10.1214/08-AIHP307.pdf, pp. 40.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem RefractedLevy2010.jointRuin
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X 0 W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) 0 V)
    (hm : Integrable (X.X 1) P) (hprofit : δ < ∫ ω, X.X 1 ω ∂P)
    (hx : 0 ≤ x) (hb : 0 ≤ b)
    (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAneg : A ⊆ Iio 0) (hBpos : B ⊆ Ici 0) :
    P {ω | lower U 0 ω < ⊤ ∧ U (lower U 0 ω).toNNReal ω ∈ A ∧
      leftValue U (lower U 0 ω).toNNReal ω ∈ B} =
      ∫⁻ y in B, X.ν {z | y+z ∈ A} *
        ENNReal.ofReal (w W V δ b x 0 * (1-δ*W (b-y))/(1-δ*W b) -
          kernel W V δ b x y) := by sorry
