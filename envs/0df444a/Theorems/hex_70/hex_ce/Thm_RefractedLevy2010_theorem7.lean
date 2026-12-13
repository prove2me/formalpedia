-- Prove2me | Theorems.hex_70.hex_ce.Thm_RefractedLevy2010_theorem7
-- name    : RefractedLevy2010.theorem7
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T12:56:39.488054+00:00
-- url     : https://prove2.me/theorems/70ce2493-7699-54a0-ae5d-c415b85be19a
-- title:
--   Theorem 7: discounted downward creeping with initial-ruin boundary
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
--    All finite interval integrals are oriented; the convolution is zero when $x<b$ since $V$ vanishes on negative arguments. Define $L_r(f)=\int_b^\infty e^{-rz}f(z)\,dz$. For $x,b\ge0$, the discounted expectation of ruin at zero is one if $x=0$ and $X$ has unbounded variation, since ruin is immediate; otherwise it is zero when $\sigma=0$. In the remaining case it equals
--
--   $$
--   \frac{\sigma^2}{2}\left(W'(x)+\delta\int_b^xV(x-z)W''(z)\,dz-\frac{L_r(W'')}{L_r(W')}w(x,0)\right),
--   $$
--
--    with the right derivative used at zero.
-- source:
--   Kyprianou and Loeffen (2010), Refracted Lévy processes, Ann. Inst. H. Poincaré Probab. Statist. 46(1), 24–44, DOI:10.1214/08-AIHP307, https://numdam.org/item/10.1214/08-AIHP307.pdf, pp. 29–30, 40. Corrects the printed pure-jump formula at x=0: a spectrally negative process of unbounded variation is regular for the negative half-line, and the refraction subtracts nonnegative drift, so the strict entrance-time infimum is zero even without downward creeping from positive reserves.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem RefractedLevy2010.theorem7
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
    exitValue P q (lower U 0)
      {ω | U (lower U 0 ω).toNNReal ω = 0} =
      if x = 0 ∧ ¬ X.BoundedVariation then 1
      else if X.σ = 0 then 0
      else X.σ^2/2 * (rightDeriv W x +
        δ * (∫ z in b..x, V (x-z)*iteratedDeriv 2 W z) -
        tailLaplace (iteratedDeriv 2 W) r b / tailLaplace (deriv W) r b *
          w W V δ b x 0) := by sorry
