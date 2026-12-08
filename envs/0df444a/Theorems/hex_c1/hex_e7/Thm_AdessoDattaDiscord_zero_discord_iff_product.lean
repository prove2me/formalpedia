-- Prove2me | Theorems.hex_c1.hex_e7.Thm_AdessoDattaDiscord_zero_discord_iff_product
-- name    : AdessoDattaDiscord.zero_discord_iff_product
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:44:14.078058+00:00
-- url     : https://prove2.me/theorems/c1e75cf5-c249-5a2b-80ca-9efce55d520c
-- title:
--   Zero Gaussian discord iff product (p. 3): $\mathcal D^{\leftarrow}(\sigma)=0\iff\sigma=\alpha\oplus\beta$, a Lebesgue-null set
-- statement:
--   1. A physical two-mode CM has zero Gaussian discord, $\mathcal D^{\leftarrow}(\sigma)=0$, if and only if it is a product CM $\sigma=\alpha\oplus\beta$ ($\gamma=0$).
--   2. The physical product CMs form a set of Lebesgue measure zero in the space of real symmetric $4\times4$ matrices, identified with $\mathbb R^{10}$ through the upper-triangle entries.
--
--   Differences from the source:
--   - reading: Gaussian discord / one-way classical correlation of a two-mode Gaussian state ϱ_AB, D← = S(ϱ_B) − S(ϱ_AB) + inf ∫dη p(η) S(ϱ_A|η) over generalized Gaussian POVMs on B (p. 2) → CM-level gaussianDiscord σ = f(√B) − f(ν₋) − f(ν₊) + inf over all physical one-mode seed CMs σ₀ (mixed included) of f(√det ε), ε = α − γ(β+σ₀)⁻¹γᵀ; gaussianClassicalCorr σ = f(√A) − the same infimum; reason: the paper's quoted facts that the conditional CM ε is outcome-independent [16] and that S(σ) = Σᵢ f(νᵢ) [18] make the state-level quantity this function of the CM; the seed range is the paper's 'generally mixed' single-mode Gaussian Π⁰_B
--   - encoding: two-mode Gaussian state / physical CM (A, B ≥ 1, ν± ≥ 1), σ_ij = Tr[ϱ{R̂_i, R̂_j}_+], R̂ = (x̂_A, p̂_A, x̂_B, p̂_B) → IsPhysical σ: σ real symmetric with σ + iΩ ≥ 0 (Ω = (0 1; −1 0)^{⊕2}), indices Fin 2 × Fin 2 in the same order, vacuum CM 𝟙; reason: the bona fide condition σ + iΩ ≥ 0 is equivalent to the paper's A, B ≥ 1, ν± ≥ 1 for two modes; every quantity depends on the CM only (displacements play no role); same instances
--   - reading: 'constitute a zero measure set' → Lebesgue measure zero of {v ∈ ℝ^{Sym2(Idx 2)} | symOfCoords v physical with γ = 0}, i.e. in the space of real symmetric 4 × 4 matrices charted by their 10 upper-triangle entries; reason: the CMs form an open-interior subset of the 10-dimensional space of symmetric matrices, and 'zero measure' refers to its Lebesgue measure
--   - reading: 'under the assumption of finite mean energy' (App. A) → no hypothesis; reason: a finite CM has finite mean energy; the hypothesis is automatic
-- source:
--   G. Adesso, A. Datta, Quantum versus classical correlations in Gaussian states, arXiv:1003.4979v2, Zero Gaussian discord iff product (p. 3), p. 3

import Mathlib
import Definitions.hex_c3.hex_24.Def_AdessoDattaDiscord_CovarianceMatrix
import Definitions.hex_55.hex_d2.Def_AdessoDattaDiscord_GaussianDiscord

open Matrix MeasureTheory

namespace AdessoDattaDiscord

/-- Zero Gaussian discord iff product (arXiv:1003.4979v2, p. 3). (a) A physical two-mode CM has
zero Gaussian discord `D←(σ) = 0` if and only if it is a product CM `σ = α ⊕ β` (`γ = 0`).
(b) The physical product CMs form a Lebesgue-null set in the space of real symmetric `4 × 4`
matrices, charted by their ten upper-triangle entries `v : Sym2 (Idx 2) → ℝ`. -/
theorem zero_discord_iff_product :
    (∀ σ : CM 2, IsPhysical σ → (gaussianDiscord σ = 0 ↔ block σ 0 1 = 0)) ∧
    volume {v : Sym2 (Idx 2) → ℝ |
      IsPhysical (symOfCoords v) ∧ block (symOfCoords v) 0 1 = 0} = 0 := by sorry

end AdessoDattaDiscord
