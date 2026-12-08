-- Prove2me | Theorems.hex_7d.hex_b5.Thm_AdessoDattaDiscord_gaussian_duality
-- name    : AdessoDattaDiscord.gaussian_duality
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:44:34.852106+00:00
-- url     : https://prove2.me/theorems/7db5fe82-dcd6-5e75-97e2-ba569845690c
-- title:
--   Gaussian duality (p. 4): $\mathcal E_G(\sigma_{AST})=\inf_{\sigma_0}f(\sqrt{\det\varepsilon})$, i.e. $\mathcal J^{\leftarrow}_G(\sigma_{AB})+\mathcal E_G(\sigma_{AST})=S(\sigma_A)$
-- statement:
--   Let $\sigma_{ABST}$ be a pure four-mode CM. The Gaussian EoF of the reduction $\sigma_{AST}$ across $A\,|\,ST$ equals $\inf_{\sigma_0\ \text{pure}}f(\sqrt{\det\varepsilon})$, with $\varepsilon$ computed from the reduction $\sigma_{AB}$; equivalently
--   $$\mathcal J^{\leftarrow}(\sigma_{AB})+\mathcal E_G(\sigma_{AST})=S(\sigma_A)=f(\sqrt{\det\sigma_A}).$$
--
--   Differences from the source:
--   - reading: Gaussian discord / one-way classical correlation of a two-mode Gaussian state ϱ_AB, D← = S(ϱ_B) − S(ϱ_AB) + inf ∫dη p(η) S(ϱ_A|η) over generalized Gaussian POVMs on B (p. 2) → CM-level gaussianDiscord σ = f(√B) − f(ν₋) − f(ν₊) + inf over all physical one-mode seed CMs σ₀ (mixed included) of f(√det ε), ε = α − γ(β+σ₀)⁻¹γᵀ; gaussianClassicalCorr σ = f(√A) − the same infimum; reason: the paper's quoted facts that the conditional CM ε is outcome-independent [16] and that S(σ) = Σᵢ f(νᵢ) [18] make the state-level quantity this function of the CM; the seed range is the paper's 'generally mixed' single-mode Gaussian Π⁰_B
--   - reading: Gaussian EoF ℰ_G: convex roof of the entropy of entanglement over decompositions into pure Gaussian states (p. 3) → gaussianEoF σ = inf {f(√det α') | σ' pure CM, σ − σ' ⪰ 0}, α' the block of mode A; reason: the paper's own CM formula ℰ_G(σ_AB) = inf_{σ'_AB ≤ σ_AB, det σ'_AB = 1} f(√det α') on p. 3; pure = all symplectic eigenvalues 1 (for two modes ⇔ det σ' = 1 for a physical σ')
--   - encoding: symplectic eigenvalues ν_i of an n-mode CM (moduli of the eigenvalues of iΩσ) → HasSymplecticSpectrum σ ν: Williamson form σ = S(⊕ⱼ νⱼ𝟙₂)Sᵀ with S Ω Sᵀ = Ω; IsPure σ: physical with all νⱼ = 1; spectra compared as multisets; reason: Williamson's theorem: for a positive-definite CM the two descriptions give the same multiset; same instances
--   - encoding: modes A, B, S, T and reductions Tr_X (σ_AST, σ_AB, σ_B) → four-mode CMs on Fin 4 × Fin 2 with (A, B, S, T) = (0, 1, 2, 3); reductions are principal submatrices (marginal τ modesAST, marginal τ modesAB, block τ 1 1); reason: the CM of a reduced Gaussian state is the principal submatrix of its modes; same instances
--   - reading: 'In the Gaussian framework, from Eq. (3) we have simply ℰ_G(σ_AST) = inf_{σ0} f(√det ε)', the Gaussian form of the Koashi–Winter relation J← + E = S(ϱ_A) [12] → for every pure four-mode CM: ℰ_G(σ_AST) = inf over pure seeds of f(√det ε(σ_AB)), and J←(σ_AB) + ℰ_G(σ_AST) = f(√det σ_A); reason: the unrestricted Koashi–Winter relation is a quoted fact and is not stated; 'from Eq. (3)' is the paper's derivation, not a hypothesis
-- source:
--   G. Adesso, A. Datta, Quantum versus classical correlations in Gaussian states, arXiv:1003.4979v2, Gaussian duality (p. 4), p. 4

import Mathlib
import Definitions.hex_c3.hex_24.Def_AdessoDattaDiscord_CovarianceMatrix
import Definitions.hex_55.hex_d2.Def_AdessoDattaDiscord_GaussianDiscord
import Definitions.hex_f5.hex_79.Def_AdessoDattaDiscord_GaussianEoF
import Definitions.hex_01.hex_68.Def_AdessoDattaDiscord_Families

open Matrix

namespace AdessoDattaDiscord

/-- Gaussian duality (arXiv:1003.4979v2, p. 4). For every pure four-mode CM `σ_ABST` (modes
`(A, B, S, T) = (0, 1, 2, 3)`): the Gaussian EoF of `σ_AST` across `A | ST` equals
`inf_{σ₀ pure} f(√det ε)` computed on `σ_AB`; equivalently `J←(σ_AB) + ℰ_G(σ_AST) = S(σ_A)`. -/
theorem gaussian_duality (τ : CM 4) (hτ : IsPure τ) :
    gaussianEoF (marginal τ modesAST) =
      sInf {x | ∃ σ₀ : CM1, IsPureSeed σ₀ ∧
        x = entropyF (Real.sqrt (condCM (marginal τ modesAB) σ₀).det)} ∧
    gaussianClassicalCorr (marginal τ modesAB) + gaussianEoF (marginal τ modesAST) =
      entropyF (Real.sqrt (block τ 0 0).det) := by sorry

end AdessoDattaDiscord
