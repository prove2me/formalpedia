-- Prove2me | Theorems.hex_be.hex_7b.Thm_UniformKIV_proposition_A_1
-- name    : UniformKIV.proposition_A_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:26:10.525908+00:00
-- url     : https://prove2.me/theorems/be7b4d85-7194-5661-b996-c55a3bd8db62
-- title:
--   Kernel bootstrap (closed form)
-- statement:
--   For every sample of size $n\ge1$, all $\lambda,\mu>0$, every realization $(h_{ij})$ of the multipliers and every $x$: $B(x)=K_{xX}(KK_{XX}+n\lambda I_n)^{-1}Dc$, where $c=(h-h^\top)\mathbf 1/\sqrt2$, $K=K_{ZZ}(K_{ZZ}+n\mu I_n)^{-1}$ and $D=K\,\mathrm{diag}(\hat\varepsilon)+(I_n-K)\,\mathrm{diag}(K\hat\varepsilon)$.
--
--   Differences from the source:
--   - encoding: B(x) for the random multipliers h_ij → ⟪B, ψ(x)⟫ for every fixed array (h_ij); reason: the identity is algebraic; it holds pointwise in the multipliers
--   - encoding: RKHSs H_x, H_z of kernels k_x, k_z with h(x) = ⟨h, k_x(x,·)⟩ → separable real Hilbert spaces H_x, H_z with measurable feature maps ψ, ϕ whose spans are dense; h(x) = ⟪h, ψ(x)⟫; reason: every RKHS is such a space with its canonical feature map, and only inner products of features enter the paper
--   - encoding: i.i.d. sample (Z_i, X_i, Y_i), i = 1..n → a sample D : Fin n → 𝒵 × 𝒳 × ℝ with the product law sampleLaw M n = P^{⊗n}; reason: standard encoding of an i.i.d. sample
-- source:
--   Lob, Singh and Vijaykumar, Uniform inference for kernel instrumental variable regression, arXiv:2511.21603v3, Proposition A.1, p. 29

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory

namespace UniformKIV

/-- **Proposition A.1** (Kernel bootstrap). Lob, Singh and Vijaykumar, *Uniform inference for
kernel instrumental variable regression*, arXiv:2511.21603v3, Proposition A.1, p. 29 (PDF 29).

For all `x`, the bootstrap process satisfies `B(x) = K_xX (K K_XX + nλ I_n)^{-1} D c` with
`c = (h - hᵀ)1/√2`, `K = K_ZZ(K_ZZ + nµ I_n)^{-1}`, `D = K diag(ε̂) + (I_n - K) diag(K ε̂)`.

**Formalization Note.** `B(x) = ⟪B, ψ(x)⟫` with `B = (1/n) Σ_i Σ_j (V̂_i - V̂_j) h_ij/√2` (p. 15,
`V̂_i` as on p. 70). The identity is algebraic: it is stated for every sample of size `n ≥ 1`,
every `λ, µ > 0` and every realization `hm` of the multiplier matrix (the Gaussian law of the
`h_ij` plays no role in it). -/
theorem proposition_A_1 {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (hn : 0 < n) (D : Fin n → 𝒵 × 𝒳 × ℝ)
    (μ lam : ℝ) (hμ : 0 < μ) (hlam : 0 < lam) :
    ∀ (hm : Fin n → Fin n → ℝ) (x : 𝒳),
      ⟪bootB M n D μ lam hm, M.ψ x⟫_ℝ = propA1Form M n D μ lam hm x := by sorry

end UniformKIV
