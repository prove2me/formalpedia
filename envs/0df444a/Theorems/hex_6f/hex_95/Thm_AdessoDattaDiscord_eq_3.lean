-- Prove2me | Theorems.hex_6f.hex_95.Thm_AdessoDattaDiscord_eq_3
-- name    : AdessoDattaDiscord.eq_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:41:59.56632+00:00
-- url     : https://prove2.me/theorems/6f9539a2-e81e-58ac-bc1e-5e91ffee3723
-- title:
--   Eq. (3) — reduction to pure seeds: $\mathcal D^{\leftarrow}=f(\sqrt B)-f(\nu_-)-f(\nu_+)+\inf_{\sigma_0}f(\sqrt{\det\varepsilon})$
-- statement:
--   Let $\sigma$ be a physical two-mode CM. The infimum of the Gaussian conditional entropy $f(\sqrt{\det\varepsilon})$, $\varepsilon=\alpha-\gamma(\beta+\sigma_0)^{-1}\gamma^T$, over all (mixed or pure) one-mode seed CMs $\sigma_0$ equals its infimum over pure seeds ($\det\sigma_0=1$). Hence
--   $$\mathcal D^{\leftarrow}(\sigma)=f(\sqrt B)-f(\nu_-)-f(\nu_+)+\inf_{\sigma_0\ \text{pure}}f(\sqrt{\det\varepsilon}),\qquad \mathcal J^{\leftarrow}(\sigma)=f(\sqrt A)-\inf_{\sigma_0\ \text{pure}}f(\sqrt{\det\varepsilon}).$$
--
--   Differences from the source:
--   - reading: Gaussian discord / one-way classical correlation of a two-mode Gaussian state ϱ_AB, D← = S(ϱ_B) − S(ϱ_AB) + inf ∫dη p(η) S(ϱ_A|η) over generalized Gaussian POVMs on B (p. 2) → CM-level gaussianDiscord σ = f(√B) − f(ν₋) − f(ν₊) + inf over all physical one-mode seed CMs σ₀ (mixed included) of f(√det ε), ε = α − γ(β+σ₀)⁻¹γᵀ; gaussianClassicalCorr σ = f(√A) − the same infimum; reason: the paper's quoted facts that the conditional CM ε is outcome-independent [16] and that S(σ) = Σᵢ f(νᵢ) [18] make the state-level quantity this function of the CM; the seed range is the paper's 'generally mixed' single-mode Gaussian Π⁰_B
--   - encoding: two-mode Gaussian state / physical CM (A, B ≥ 1, ν± ≥ 1), σ_ij = Tr[ϱ{R̂_i, R̂_j}_+], R̂ = (x̂_A, p̂_A, x̂_B, p̂_B) → IsPhysical σ: σ real symmetric with σ + iΩ ≥ 0 (Ω = (0 1; −1 0)^{⊕2}), indices Fin 2 × Fin 2 in the same order, vacuum CM 𝟙; reason: the bona fide condition σ + iΩ ≥ 0 is equivalent to the paper's A, B ≥ 1, ν± ≥ 1 for two modes; every quantity depends on the CM only (displacements play no role); same instances
-- source:
--   G. Adesso, A. Datta, Quantum versus classical correlations in Gaussian states, arXiv:1003.4979v2, Eq. (3), p. 2

import Mathlib
import Definitions.hex_c3.hex_24.Def_AdessoDattaDiscord_CovarianceMatrix
import Definitions.hex_55.hex_d2.Def_AdessoDattaDiscord_GaussianDiscord

open Matrix

namespace AdessoDattaDiscord

/-- Eq. (3) (arXiv:1003.4979v2, p. 2). For every physical two-mode CM, the infimum of the Gaussian
conditional entropy `f(√det ε)` over all (mixed or pure) one-mode seed CMs equals its infimum over
pure seeds; hence `D←(σ) = f(√B) − f(ν₋) − f(ν₊) + inf_{σ₀ pure} f(√det ε)` and
`J←(σ) = f(√A) − inf_{σ₀ pure} f(√det ε)`. -/
theorem eq_3 (σ : CM 2) (hσ : IsPhysical σ) :
    condEntropyInf σ =
      sInf {x | ∃ σ₀ : CM1, IsPureSeed σ₀ ∧ x = entropyF (Real.sqrt (condCM σ σ₀).det)} ∧
    gaussianDiscord σ = entropyF (Real.sqrt (invB σ)) - entropyF (nuMinus σ) -
      entropyF (nuPlus σ) +
      sInf {x | ∃ σ₀ : CM1, IsPureSeed σ₀ ∧ x = entropyF (Real.sqrt (condCM σ σ₀).det)} ∧
    gaussianClassicalCorr σ = entropyF (Real.sqrt (invA σ)) -
      sInf {x | ∃ σ₀ : CM1, IsPureSeed σ₀ ∧ x = entropyF (Real.sqrt (condCM σ σ₀).det)} := by sorry

end AdessoDattaDiscord
