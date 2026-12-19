-- Prove2me | Theorems.hex_6e.hex_cf.Thm_UniformKIV_lemma_A_1
-- name    : UniformKIV.lemma_A_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:25:46.998975+00:00
-- url     : https://prove2.me/theorems/6ecfb631-d849-5d20-bf1f-810040682412
-- title:
--   Dual characterization of the regularized KIV estimator
-- statement:
--   Assume the standing conditions. For all $\lambda,\mu>0$, every $h\in H_x$ minimizes the adversarial objective (2) if and only if $h=h_{\mu,\lambda}$, and minimizes the regression objective $\|(S_z+\mu)^{-1/2}S(h_0-h)\|^2_{H_z}+\lambda\|h\|^2_{H_x}$ (3) if and only if $h=h_{\mu,\lambda}=T_{\mu,\lambda}^{-1}S^*(S_z+\mu)^{-1}Sh_0$.
--
--   Differences from the source:
--   - reading: the solution to (2) coincides with the solution to (3), h_{µ,λ} = argmin (3) → each objective has exactly one minimizer over H_x and it is h_{µ,λ} = T_{µ,λ}^{-1} S*(S_z+µ)^{-1} S h0; reason: this is how h_{µ,λ} is used throughout (e.g. Lemma C.3)
--   - encoding: RKHSs H_x, H_z of kernels k_x, k_z with h(x) = ⟨h, k_x(x,·)⟩ → separable real Hilbert spaces H_x, H_z with measurable feature maps ψ, ϕ whose spans are dense; h(x) = ⟪h, ψ(x)⟫; reason: every RKHS is such a space with its canonical feature map, and only inner products of features enter the paper
--   - encoding: (S_z+µ)^{-1}, T_{µ,λ}^{-1} and ‖(S_z+µ)^{-1/2} g‖² → Ring.inverse in the operator ring, and ⟪g, (S_z+µ)^{-1} g⟫ for the squared norm; reason: all inverted operators are invertible for µ, λ > 0, so the junk value never occurs; the square-norm identity is exact
-- source:
--   Lob, Singh and Vijaykumar, Uniform inference for kernel instrumental variable regression, arXiv:2511.21603v3, Lemma A.1, p. 26

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory

namespace UniformKIV

/-- **Lemma A.1** (Dual characterization of the regularized KIV estimator). Lob, Singh and
Vijaykumar, *Uniform inference for kernel instrumental variable regression*, arXiv:2511.21603v3,
Lemma A.1, p. 26 (PDF 26).

For all `λ, µ > 0` the adversarial objective (2) and the regression objective (3) have the same
solution, `h_{µ,λ} = argmin_h ‖(S_z+µ)^{-1/2} S(h0 - h)‖² + λ‖h‖²`.

**Formalization Note.** "The solution" is read as: each objective has exactly one minimizer
over `H_x`, and it is the population KIV solution `h_{µ,λ} = T_{µ,λ}^{-1} S*(S_z+µ)^{-1} S h0`
(`hml`), which is how `h_{µ,λ}` is used everywhere else in the paper (e.g. Lemma C.3). The
maintained conditions (`Standing`: bounded measurable features, `|ε| ≤ σ̄`, `E(ε|Z) = 0`) are
those of Section 2.1, used in the proof (Bochner integrability, `E[{Y - h(X)}ϕ(Z)] = S(h0 - h)`). -/
theorem lemma_A_1 {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar : ℝ) (hM : Standing M κx κz σbar)
    (μ lam : ℝ) (hμ : 0 < μ) (hlam : 0 < lam) :
    ∀ h : Hx, (IsMinOn (advObj M μ lam) Set.univ h ↔ h = hml M μ lam) ∧
      (IsMinOn (regObj M μ lam) Set.univ h ↔ h = hml M μ lam) := by sorry

end UniformKIV
