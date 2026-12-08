-- Prove2me | Theorems.hex_b3.hex_8e.Thm_Noba2018_Periodic_zero_classical_barrier_limit
-- name    : Noba2018.Periodic.zero_classical_barrier_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:51:26.624401+00:00
-- url     : https://prove2.me/theorems/b38e68d7-c2e5-5ce7-9dce-f708f0f079b2
-- title:
--   Support: zero classical barrier asymptotics
-- statement:
--   Let $W=W^{(q)}$, $V_r=W^{(q+r)}$, $\phi_r=\Phi(q+r)$, $g_r(b)=\phi_r Z^{(q)}(b,\phi_r)-rW(b)$, and
--   $$A_r(b,x)=W(x)+r\int_0^{x-b}V_r(y)W(x-y)\,dy-rW(b)\overline V_r(x-b)-V_r(x-b)g_r(b)/\phi_r,$$
--   with zero convolution for $x\leq b$. Under the risk-model, complete-monotonicity and scale-function assumptions with $q>0$, suppose the classical barrier is zero. Then every positive-intensity periodic candidate is zero. In unbounded variation, $A_r(0,x)=0$ for all $r>0$ and $x\geq0$. In bounded variation, jump activity is finite,
--   $$\frac{r}{\phi_r(\phi_r-rW(0))}\to\frac1{W'(0+)},\qquad \frac{A_r(0,x)}{W(0)}\to1$$
--   as $r\to\infty$, for each $x\geq0$, with the extended-slope quotient interpreted as in the imported definition.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; Proposition 6.1(ii), equation (6.4).

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem zero_classical_barrier_limit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hcm : KLP2012.CompletelyMonotoneDensity L)
    (V : ℝ → ℝ → ℝ) (hV : ∀ r > 0, IsScaleFunction L (q+r) (V r)) :
    classicalBarrier W = 0 →
    let A : ℝ → ℝ → ℝ → ℝ := (fun r b x => W x+r*convolution W (V r) b x-r*W b*Wbar (V r) (x-b)-V r (x-b)*g L q r W b/phi L (q+r))
    (∀ r > 0, candidate L q r W = 0) ∧
    (¬ L.BoundedVariation → ∀ r > 0, ∀ x ≥ 0, A r 0 x = 0) ∧
    (L.BoundedVariation →
      L.ν (Iio (0 : ℝ)) < ⊤ ∧
      Tendsto (fun r => r/(phi L (q+r)*(phi L (q+r)-r*W 0)))
        atTop (𝓝 (divE 1 (derivZeroPlus W))) ∧
      ∀ x ≥ 0, Tendsto (fun r => A r 0 x/W 0) atTop (𝓝 1)) := by
  sorry

end Noba2018.Periodic
