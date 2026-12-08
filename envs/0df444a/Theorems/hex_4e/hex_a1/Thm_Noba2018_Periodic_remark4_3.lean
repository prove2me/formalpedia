-- Prove2me | Theorems.hex_4e.hex_a1.Thm_Noba2018_Periodic_remark4_3
-- name    : Noba2018.Periodic.remark4_3
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:51:39.322809+00:00
-- url     : https://prove2.me/theorems/4ea1fce7-0196-5e58-ba81-04848ecaedab
-- title:
--   Remark 4.3: Gaussian root asymptotics and eventual positive barrier
-- statement:
--   Under the risk-model and complete-monotonicity assumptions, let $q>0$, $W=W^{(q)}$ and $\sigma>0$. Write $J=\int_{(-1,0)}|z|\,\nu(dz)$ and $\theta_r=\Phi(q+r)$. Then $\sigma\theta_r/\sqrt{2r}\to1$. Put
--   $$R(r)=\frac{\sigma}{\sqrt{2r}}\left(r-\frac{\sigma^2}{2}\theta_r^2\right).$$
--   If $J$ is finite, $R(r)$ converges to the adjusted drift $c-\int_{(-1,0)}z\,\nu(dz)$, where $c$ is the compensated triplet drift. If $J$ is infinite, $R(r)$ tends to positive infinity. In either the infinite-moment case or the finite-moment case with positive adjusted drift, the periodic barrier is strictly positive for all sufficiently large $r$.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Remark 4.3, p. 12 of the preprint; finite-moment qualification and infinite-moment extension derived from equation (2.1).

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem remark4_3 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hcm : KLP2012.CompletelyMonotoneDensity L)
    (hσ : 0 < L.σ) :
    let J := ∫⁻ z in Ioo (-1 : ℝ) 0, ENNReal.ofReal |z| ∂L.ν
    let R := fun r : ℝ => L.σ / Real.sqrt (2*r) *
      (r - L.σ^2/2 * phi L (q+r)^2)
    Tendsto (fun r : ℝ => L.σ * phi L (q+r) / Real.sqrt (2*r))
      atTop (𝓝 1) ∧
    (J < ⊤ → Tendsto R atTop (𝓝 L.drift)) ∧
    (J = ⊤ → Tendsto R atTop atTop) ∧
    ((J = ⊤ ∨ (J < ⊤ ∧ 0 < L.drift)) →
      ∀ᶠ r in atTop, 0 < candidate L q r W) := by
  sorry

end Noba2018.Periodic
