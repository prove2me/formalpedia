-- Prove2me | Theorems.hex_bc.hex_ee.Thm_SelectionBiasReg_corollary_E_8
-- name    : SelectionBiasReg.corollary_E_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:53.89486+00:00
-- url     : https://prove2.me/theorems/bcee32f7-d1af-51f6-a8af-7d3e04310d74
-- title:
--   Corollary E.8 — the plug-in Wald ellipsoid is an asymptotically valid $(1-\delta)$ confidence region
-- statement:
--   Let $c_\delta$ satisfy $\Pr(\chi^2_d>c_\delta)=\delta$. Then $C_\delta=\{\beta:n(\hat\beta-\beta)^\top\hat\Sigma_n^{-1}(\hat\beta-\beta)\le c_\delta\}$ satisfies $\lim_n\Pr(\beta^\star\in C_\delta)=1-\delta$.
--
--   Differences from the source:
--   - reading: asymptotically valid $(1-\delta)$ confidence region → $\lim_{n\to\infty}\Pr(\beta^\star\in C_\delta)=1-\delta$; reason: the limit given by the proof's $\chi^2_d$ convergence
--   - encoding: $\hat\Sigma_n^{-1}$ and $\chi^2_d$ → Mathlib's inverse ($0$ when singular); the law of $\|Z\|^2$, $Z$ standard Gaussian; reason: the singular event has vanishing probability; same law
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Corollary E.8, p. 71

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical
import Definitions.hex_b7.hex_d4.Def_SelectionBiasReg_IPW

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Corollary E.8 (Asymptotic Confidence Region)** (Kher, Lee, Mehrotra and Zampetakis,
arXiv:2609.38608v1, Corollary E.8, p. 71). Let `c_δ` satisfy `Pr(χ²_d > c_δ) = δ`. Then
`C_δ = {β ∈ ℝ^d : n (β̂ − β)⊤ Σ̂_n⁻¹ (β̂ − β) ≤ c_δ}` is an asymptotically valid `(1 − δ)` confidence
region for `β⋆`.

**Formalization Note.** Under the assumptions of Theorem E.7 (in force for this corollary,
p. 71) and `δ ∈ (0, 1)`. "Asymptotically valid `(1 − δ)`" is read as
`lim_{n→∞} Pr(β⋆ ∈ C_δ) = 1 − δ`, the limit given by the `χ²_d` convergence of the proof.
`Σ̂_n = M̂_n⁻¹ B̂_n M̂_n⁻¹` is the plug-in covariance of p. 71, and `Σ̂_n⁻¹` is Mathlib's inverse
(`0` on the event that `Σ̂_n` is singular, whose probability tends to zero). -/
theorem corollary_E_8 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} (X : ℕ → Ω → Rd d) (ξ U : ℕ → Ω → ℝ) (s : Rd d → ℝ → ℝ) (β : Rd d) (α : ℝ)
    (hS : IPWSample P X ξ U) (hs : IsSelector s) (h4 : Assumption4 P (ξ 0))
    (h5 : Assumption5 P (X 0)) (h6 : Assumption6 s α)
    (hX4 : Integrable (fun ω => ‖X 0 ω‖ ^ 4) P) (δ cδ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hc : chiSqTail d cδ = ENNReal.ofReal δ) :
    Filter.Tendsto
      (fun n : ℕ => P {ω | (n : ℝ) * ∑ i, ∑ j, (betaHatN s β X ξ U n ω - β) i *
          (sigmaHatN s β X ξ U n ω)⁻¹ i j * (betaHatN s β X ξ U n ω - β) j ≤ cδ})
      Filter.atTop (nhds (ENNReal.ofReal (1 - δ))) := by sorry

end SelectionBiasReg
