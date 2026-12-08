-- Prove2me | Theorems.hex_51.hex_60.Thm_Noba2018_Periodic_resolvent_uniform_limit
-- name    : Noba2018.Periodic.resolvent_uniform_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:51:14.108059+00:00
-- url     : https://prove2.me/theorems/5160c8aa-2aeb-553a-9d41-bb4e9d742103
-- title:
--   Support: uniform resolvent convergence above a positive classical barrier
-- statement:
--   Let $W=W^{(q)}$, $V_r=W^{(q+r)}$, $\phi_r=\Phi(q+r)$, and $g_r(b)=\phi_r Z^{(q)}(b,\phi_r)-rW(b)$. Define
--   $$A_r(b,x)=W(x)+r\int_0^{x-b}V_r(y)W(x-y)\,dy-rW(b)\overline V_r(x-b)-V_r(x-b)g_r(b)/\phi_r,$$
--   where the convolution is zero when $x\leq b$, and
--   $$B_r(y)=r\left(V_r(y)/\phi_r^2-\overline{\overline V}_r(y)\right).$$
--   For $r>0$, $b\geq0$ and $x\geq b$, the periodic profile equals $rA_r(b,x)/(\phi_r g_r(b))+B_r(x-b)$. For fixed $0<b_0<\bar b<x$, as $r\to\infty$, $A_r(b,x)/W(b)\to1$ and $B_r(x-b)\to x-b$ uniformly for $b\in[b_0,\bar b]$. Also $B_r(y)\to y$ for every $y\geq0$. Underlying assumptions are the risk model, positive discount, completely monotone density and the indicated scale functions.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; Proposition 6.1, equations (6.1)–(6.3).

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem resolvent_uniform_limit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hcm : KLP2012.CompletelyMonotoneDensity L)
    (V : ℝ → ℝ → ℝ) (hV : ∀ r > 0, IsScaleFunction L (q+r) (V r)) :
    let A : ℝ → ℝ → ℝ → ℝ := (fun r b x => W x+r*convolution W (V r) b x-r*W b*Wbar (V r) (x-b)-V r (x-b)*g L q r W b/phi L (q+r))
    let B : ℝ → ℝ → ℝ := (fun r y => r*(V r y/(phi L (q+r))^2-Wdouble (V r) y))
    (∀ r > 0, ∀ b ≥ 0, ∀ x ≥ b,
      profile L q r W (V r) b x =
        r*A r b x/(phi L (q+r)*g L q r W b)+B r (x-b)) ∧
    (∀ b0 x : ℝ, 0 < b0 → b0 < classicalBarrier W → classicalBarrier W < x →
      ∀ ε > 0, ∀ᶠ r in atTop, ∀ b ∈ Icc b0 (classicalBarrier W),
        |A r b x/W b-1| < ε ∧ |B r (x-b)-(x-b)| < ε) ∧
    (∀ y ≥ 0, Tendsto (fun r => B r y) atTop (𝓝 y)) := by
  sorry

end Noba2018.Periodic
