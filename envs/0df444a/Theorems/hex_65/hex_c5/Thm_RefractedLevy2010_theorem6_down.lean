-- Prove2me | Theorems.hex_65.hex_c5.Thm_RefractedLevy2010_theorem6_down
-- name    : RefractedLevy2010.theorem6_down
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T12:54:59.938211+00:00
-- url     : https://prove2.me/theorems/65c5e023-c5d2-5f1a-9898-a1f86dde818f
-- title:
--   Theorem 6(ii): lower-killed resolvent
-- statement:
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. For real $x,b$, let $U$ be an adapted càdlàg solution, jointly measurable in time and outcome, of
--
--   $$
--   U_t=x+X_t-\delta\int_0^t{\bf1}_{\{U_s>b\}}\,ds,\quad t\ge0,
--   $$
--
--    holding simultaneously for all times almost surely. Let $q>0$. Let $W$ and $V$ be the $q$-scale functions of $X$ and of the drift-shifted exponent $\psi(\theta)-\delta\theta$, respectively. Write $r=\varphi(q)$ for the greatest nonnegative root of $\psi(\theta)-\delta\theta=q$. Write $T_a^+=\inf\{t>0:U_t>a\}$ and $T_0^-=\inf\{t>0:U_t<0\}$, with infinite infimum for an empty set. Discounted exit expectations have zero contribution from infinite times. Define
--
--   $$
--   w(x,y)=W(x-y)+\delta\int_b^x V(x-z)W'(z-y)\,dz,\qquad k(x,y)=\begin{cases}V(x-y)&y\ge b,\\ w(x,y)&y<b.\end{cases}
--   $$
--
--    All finite interval integrals are oriented; the convolution is zero when $x<b$ since $V$ vanishes on negative arguments. Define $L_r(f)=\int_b^\infty e^{-rz}f(z)\,dz$. For a killing time $T$ and a Borel set $B$, let $R_T(B)=\mathbb E[\int_0^\infty e^{-qt}{\bf1}_{\{U_t\in B,\ t<T\}}dt]$. A density assertion means the indicated real function is measurable, nonnegative almost everywhere and $R_T(B)=\int_B f(y)\,dy$ for every Borel $B$, interpreted as a nonnegative extended integral. For $x,b\ge0$ the density of the resolvent killed at $T_0^-$ is zero for $y<0$ and otherwise is
--
--   $$
--   \frac{w(x,0)}{L_r(W')}C(y)-k(x,y),
--   $$
--
--    where $C(y)=e^{-ry}/\delta$ for $y\ge b$ and $C(y)=L_r(z\mapsto W'(z-y))$ for $y<b$.
-- source:
--   Kyprianou and Loeffen (2010), Refracted Lévy processes, Ann. Inst. H. Poincaré Probab. Statist. 46(1), 24–44, DOI:10.1214/08-AIHP307, https://numdam.org/item/10.1214/08-AIHP307.pdf, pp. 29.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem RefractedLevy2010.theorem6_down
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (r : ℝ) (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (hx : 0 ≤ x) (hb : 0 ≤ b) :
    HasDensity P U q (lower U 0) (downDensity W V δ b r x) := by sorry
