-- Prove2me | Theorems.hex_ad.hex_6a.Thm_PlaceboDiscontinuity_lemma_G_1
-- name    : PlaceboDiscontinuity.lemma_G_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:45.781588+00:00
-- url     : https://prove2.me/theorems/ad6a053b-c504-5994-841a-f24bca23f1bd
-- title:
--   Lemma G.1 — partially linear DGP with α_u ≠ 0 yields partially linear bridges (equation (1))
-- statement:
--   Lemma G.1 (p. 86). Let $U$ and $W$ be real, $f$ bounded and continuous on a punctured neighbourhood $\mathcal D(\delta)$ of $d^*$, $Y=f(D)+\beta_uU+\eta_y$ with $E[\eta_y\mid D,Z,U]=0$, and $W=\alpha_0+\alpha_uU+\eta_w$ with $E[\eta_w\mid D,Z,U]=0$, $\alpha_u\ne0$. Then with $g(t)=f(t+d^*)-(\beta_u/\alpha_u)\alpha_0$ and $\gamma=\beta_u/\alpha_u$, the partially linear functions $h_\pm(d-d^*,w)=g(d-d^*)+w\gamma$ solve $E[Y\mid D=d,U=u]=\int h_\pm(d-d^*,w)\,dP(w\mid D=d,U=u)$ for every $d\in\mathcal D(\delta)$ and $u$, and $g$ is continuous on $(-\delta,0)$ and $(0,\delta)$: the confounding bridges satisfy equation (1).
--
--   Differences from the source:
--   - encoding: conditioning on D = d (and on U = u, Z = z) through densities, at single points including d* → a pointwise family of Markov kernels (law of U given D = d; of Z given D, U; of U given D, Z; of the noise given D, Z, U) defined for every d, with coherent disintegrations, P(u | d, z) ≪ P(u | d), measurable structural maps, and observed variables equal to the structural maps (so Assumption 2a holds by construction); reason: Mathlib's conditional expectation is only a.e.-defined and says nothing at d*; these are the paper's density-based conditional laws (Assumption 2c, p. 9)
--   - reading: E[η_y | D, Z, U] = 0 and E[η_w | D, Z, U] = 0 → for every (d, z, u) the noise is integrable with conditional mean 0, and η_y, η_w are integrable given D = d, U = u; reason: pointwise conditional-law reading; integrability is presupposed by the conditional means
--   - reading: "the confounding bridges satisfy equation (1)" → the partially linear h(t, w) = g(t) + wγ with the explicit g, γ of the proof (p. 87) solve the bridge equation; g is continuous on each side, not continuously differentiable as equation (1) asks; reason: Lemma G.1 assumes only continuity of f, so the C¹ clause of equation (1) is not available
--   - generalization: bridge equation almost surely → for every u; reason: the computation of p. 87 holds pointwise and implies the almost-sure statement
-- source:
--   arXiv:2507.12693v2, Lemma G.1, p. 86

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace PlaceboDiscontinuity

/-- Lemma G.1 (sufficient conditions for partial linearity, p. 86). Let `U` and `W` be real, let
`f` be bounded and continuous on a punctured neighbourhood `D(δ)` of `d*`, and suppose
`Y = f(D) + β_u U + η_y` with `E[η_y | D, Z, U] = 0` and `W = α₀ + α_u U + η_w` with
`E[η_w | D, Z, U] = 0`, `α_u ≠ 0`. Then the partially linear functions
`h_±(d − d*, w) = g(d − d*) + w γ` with `g(t) = f(t + d*) − (β_u/α_u) α₀` and `γ = β_u/α_u` solve the
bridge equation `E[Y | D = d, U = u] = ∫ h_±(d − d*, w) dP(w | D = d, U = u)` on both sides of the
cutoff, with `g` continuous on `(−δ, 0)` and on `(0, δ)`: the bridges satisfy equation (1). -/
theorem lemma_G_1 {𝒵 Ha : Type*} [MeasurableSpace 𝒵] [MeasurableSpace Ha]
    (M : Model 𝒵 ℝ ℝ ℝ ℝ Ha) (f : ℝ → ℝ) (βu α0 αu δ : ℝ) (hδ : 0 < δ)
    (hfb : ∃ C, ∀ d, |f d| ≤ C) (hfc : ContinuousOn f (Dnbhd M.dstar δ))
    (hY : ∀ a d z u ηy, M.Y a d z u ηy = f d + βu * u + ηy)
    (hηy : ∀ d z u, Integrable (fun η : ℝ × ℝ × Ha => η.1) (M.noise (d, z, u)) ∧
      ∫ η, η.1 ∂(M.noise (d, z, u)) = 0)
    (hW : ∀ a d z u ηw, M.W a d z u ηw = α0 + αu * u + ηw)
    (hηw : ∀ d z u, Integrable (fun η : ℝ × ℝ × Ha => η.2.1) (M.noise (d, z, u)) ∧
      ∫ η, η.2.1 ∂(M.noise (d, z, u)) = 0)
    (hαu : αu ≠ 0)
    (hintY : ∀ d u, Integrable (fun p : 𝒵 × (ℝ × ℝ × Ha) => p.2.1) (M.lawDU d u))
    (hintW : ∀ d u, Integrable (fun p : 𝒵 × (ℝ × ℝ × Ha) => p.2.2.1) (M.lawDU d u)) :
    (ContinuousOn (fun t => f (t + M.dstar) - βu / αu * α0) (Ioo 0 δ) ∧
      ContinuousOn (fun t => f (t + M.dstar) - βu / αu * α0) (Ioo (-δ) 0)) ∧
    ∀ d ∈ Dnbhd M.dstar δ, ∀ u : ℝ,
      M.EY_DU d u = ∫ w, ((f (d - M.dstar + M.dstar) - βu / αu * α0) + w * (βu / αu))
        ∂(M.lawW_DU d u) := by sorry

end PlaceboDiscontinuity
