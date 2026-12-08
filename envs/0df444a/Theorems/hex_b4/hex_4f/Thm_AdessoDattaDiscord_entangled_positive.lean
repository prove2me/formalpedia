-- Prove2me | Theorems.hex_b4.hex_4f.Thm_AdessoDattaDiscord_entangled_positive
-- name    : AdessoDattaDiscord.entangled_positive
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:41:49.928606+00:00
-- url     : https://prove2.me/theorems/b44f1b6d-3b1c-5f72-bcbe-68845d39c9fd
-- title:
--   Positive discord of entangled states (p. 3): $\tilde\nu_-<1\Rightarrow\mathcal D^{\leftarrow}>0$
-- statement:
--   Every entangled physical two-mode CM ($\tilde\nu_-<1$) has strictly positive Gaussian discord $\mathcal D^{\leftarrow}(\sigma)>0$.
--
--   Differences from the source:
--   - reading: Gaussian discord / one-way classical correlation of a two-mode Gaussian state ϱ_AB, D← = S(ϱ_B) − S(ϱ_AB) + inf ∫dη p(η) S(ϱ_A|η) over generalized Gaussian POVMs on B (p. 2) → CM-level gaussianDiscord σ = f(√B) − f(ν₋) − f(ν₊) + inf over all physical one-mode seed CMs σ₀ (mixed included) of f(√det ε), ε = α − γ(β+σ₀)⁻¹γᵀ; gaussianClassicalCorr σ = f(√A) − the same infimum; reason: the paper's quoted facts that the conditional CM ε is outcome-independent [16] and that S(σ) = Σᵢ f(νᵢ) [18] make the state-level quantity this function of the CM; the seed range is the paper's 'generally mixed' single-mode Gaussian Π⁰_B
--   - encoding: two-mode Gaussian state / physical CM (A, B ≥ 1, ν± ≥ 1), σ_ij = Tr[ϱ{R̂_i, R̂_j}_+], R̂ = (x̂_A, p̂_A, x̂_B, p̂_B) → IsPhysical σ: σ real symmetric with σ + iΩ ≥ 0 (Ω = (0 1; −1 0)^{⊕2}), indices Fin 2 × Fin 2 in the same order, vacuum CM 𝟙; reason: the bona fide condition σ + iΩ ≥ 0 is equivalent to the paper's A, B ≥ 1, ν± ≥ 1 for two modes; every quantity depends on the CM only (displacements play no role); same instances
--   - reading: entangled / separable two-mode Gaussian state → IsEntangled σ :⇔ ν̃₋ < 1, IsSeparable σ :⇔ ν̃₋ ≥ 1, ν̃₋ computed from the invariants with C ↦ −C; reason: the paper's own criterion on p. 2 (Simon [15]); no convex-hull separability predicate is used
--   - reading: 'For every entangled state the quantum discord is strictly positive (since S(ϱ_B) − S(ϱ_AB) > 0)' → the Gaussian discord of every entangled two-mode Gaussian CM is positive; the parenthetical is not a hypothesis or a conclusion; reason: the sentence sits in the paper's Gaussian section; the parenthetical justification is not true for all entangled states and is not part of the claim
-- source:
--   G. Adesso, A. Datta, Quantum versus classical correlations in Gaussian states, arXiv:1003.4979v2, Positive discord of entangled states (p. 3), p. 3

import Mathlib
import Definitions.hex_c3.hex_24.Def_AdessoDattaDiscord_CovarianceMatrix
import Definitions.hex_55.hex_d2.Def_AdessoDattaDiscord_GaussianDiscord

namespace AdessoDattaDiscord

/-- Positive discord of entangled states (arXiv:1003.4979v2, p. 3). Every entangled physical
two-mode CM (`ν̃₋ < 1`) has strictly positive Gaussian discord. -/
theorem entangled_positive (σ : CM 2) (hσ : IsPhysical σ) (hent : IsEntangled σ) :
    0 < gaussianDiscord σ := by sorry

end AdessoDattaDiscord
