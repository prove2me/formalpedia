-- Prove2me | Theorems.hex_52.hex_39.Thm_AdessoDattaDiscord_eq_7
-- name    : AdessoDattaDiscord.eq_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:46:57.730045+00:00
-- url     : https://prove2.me/theorems/523914fe-17c4-5219-90cf-501b4568ce34
-- title:
--   Eq. (7) — $2\log\coth r\le\mathcal D^{\leftarrow}\le\max\{\mathcal E_G,2\cosh^2r\log\coth r\}$ for entangled two-mode Gaussian states, with tightness
-- statement:
--   Let $\varphi(r)=f(1+2\sinh^{-2}r)$ for $r>0$.
--
--   1. For every physical entangled two-mode CM there is a unique $r>0$ with $\mathcal E_G(\sigma)=\varphi(r)$, and for this $r$
--   $$2\log(\coth r)\le\mathcal D^{\leftarrow}(\sigma)\le\max\{\mathcal E_G(\sigma),\,2\cosh^2r\log(\coth r)\}.$$
--   2. For $r>0$, the second term exceeds $\varphi(r)$ exactly in the low-entanglement regime $\varphi(r)<2\log2$.
--   3. For the states $\sigma(r,s)$ of Eq. (6) at fixed $r>0$, as $s\to\infty$: $\mathcal E_G\to\varphi(r)$, $\mathcal D^{\rightarrow}\to2\cosh^2r\log(\coth r)$ and $\mathcal D^{\leftarrow}\to2\log(\coth r)$.
--   4. On pure two-mode CMs, $\mathcal D^{\leftarrow}=\mathcal E_G$ (the leftmost bound is reached).
--
--   Differences from the source:
--   - reading: Gaussian discord / one-way classical correlation of a two-mode Gaussian state ϱ_AB, D← = S(ϱ_B) − S(ϱ_AB) + inf ∫dη p(η) S(ϱ_A|η) over generalized Gaussian POVMs on B (p. 2) → CM-level gaussianDiscord σ = f(√B) − f(ν₋) − f(ν₊) + inf over all physical one-mode seed CMs σ₀ (mixed included) of f(√det ε), ε = α − γ(β+σ₀)⁻¹γᵀ; gaussianClassicalCorr σ = f(√A) − the same infimum; reason: the paper's quoted facts that the conditional CM ε is outcome-independent [16] and that S(σ) = Σᵢ f(νᵢ) [18] make the state-level quantity this function of the CM; the seed range is the paper's 'generally mixed' single-mode Gaussian Π⁰_B
--   - encoding: two-mode Gaussian state / physical CM (A, B ≥ 1, ν± ≥ 1), σ_ij = Tr[ϱ{R̂_i, R̂_j}_+], R̂ = (x̂_A, p̂_A, x̂_B, p̂_B) → IsPhysical σ: σ real symmetric with σ + iΩ ≥ 0 (Ω = (0 1; −1 0)^{⊕2}), indices Fin 2 × Fin 2 in the same order, vacuum CM 𝟙; reason: the bona fide condition σ + iΩ ≥ 0 is equivalent to the paper's A, B ≥ 1, ν± ≥ 1 for two modes; every quantity depends on the CM only (displacements play no role); same instances
--   - reading: entangled / separable two-mode Gaussian state → IsEntangled σ :⇔ ν̃₋ < 1, IsSeparable σ :⇔ ν̃₋ ≥ 1, ν̃₋ computed from the invariants with C ↦ −C; reason: the paper's own criterion on p. 2 (Simon [15]); no convex-hull separability predicate is used
--   - reading: Gaussian EoF ℰ_G: convex roof of the entropy of entanglement over decompositions into pure Gaussian states (p. 3) → gaussianEoF σ = inf {f(√det α') | σ' pure CM, σ − σ' ⪰ 0}, α' the block of mode A; reason: the paper's own CM formula ℰ_G(σ_AB) = inf_{σ'_AB ≤ σ_AB, det σ'_AB = 1} f(√det α') on p. 3; pure = all symplectic eigenvalues 1 (for two modes ⇔ det σ' = 1 for a physical σ')
--   - reading: 'ℰ_G(σ_AB) = f(1 + 2 sinh⁻² r) implicitly defines r'; 'for a given ℰ_G' → ∃! r > 0 with gaussianEoF σ = φ(r) for every entangled σ, and both bounds for every r > 0 with gaussianEoF σ = φ(r); reason: φ is a strictly decreasing bijection (0, ∞) → (0, ∞) and ℰ_G > 0 on entangled CMs, so the implicit definition is stated together with the existence and uniqueness of r
--   - reading: 'corresponds to D→ of the states of Eq. (6) in the limit s → ∞'; 'is instead reached on pure states'; the lower bound 'corresponds to D← of those states' → clause 3 (limits as s → ∞ at fixed r, with ℰ_G → φ(r)) and clause 4 (D← = ℰ_G on pure CMs); reason: tightness sentences encoded as the limits and the identity they assert
-- source:
--   G. Adesso, A. Datta, Quantum versus classical correlations in Gaussian states, arXiv:1003.4979v2, Eq. (7), p. 3

import Mathlib
import Definitions.hex_c3.hex_24.Def_AdessoDattaDiscord_CovarianceMatrix
import Definitions.hex_55.hex_d2.Def_AdessoDattaDiscord_GaussianDiscord
import Definitions.hex_f5.hex_79.Def_AdessoDattaDiscord_GaussianEoF
import Definitions.hex_01.hex_68.Def_AdessoDattaDiscord_Families

open Matrix Filter Topology

namespace AdessoDattaDiscord

/-- Eq. (7) and the lower bound (arXiv:1003.4979v2, pp. 3-4). With `φ(r) = f(1 + 2 sinh⁻² r)`:
(i) every physical entangled two-mode CM has a unique `r > 0` with `ℰ_G(σ) = φ(r)`, and for it
`2 log(coth r) ≤ D←(σ) ≤ max{ℰ_G(σ), 2 cosh² r log(coth r)}`; (ii) the second term dominates
exactly in the regime `ℰ_G < 2 log 2`; (iii) for the states (6) at fixed `r`, as `s → ∞`,
`ℰ_G → φ(r)`, `D→ → 2 cosh² r log(coth r)` and `D← → 2 log(coth r)`; (iv) on pure CMs `D← = ℰ_G`. -/
theorem eq_7 :
    (∀ σ : CM 2, IsPhysical σ → IsEntangled σ →
      (∃! r : ℝ, 0 < r ∧ gaussianEoF σ = eofOfR r) ∧
      ∀ r : ℝ, 0 < r → gaussianEoF σ = eofOfR r →
        gaussianDiscord σ ≤
            max (gaussianEoF σ) (2 * Real.cosh r ^ 2 * Real.log (Real.cosh r / Real.sinh r)) ∧
          2 * Real.log (Real.cosh r / Real.sinh r) ≤ gaussianDiscord σ) ∧
    (∀ r : ℝ, 0 < r →
      (eofOfR r < 2 * Real.cosh r ^ 2 * Real.log (Real.cosh r / Real.sinh r) ↔
        eofOfR r < 2 * Real.log 2)) ∧
    (∀ r : ℝ, 0 < r →
      Tendsto (fun s : ℝ => gaussianEoF (sigma6 r s)) atTop (𝓝 (eofOfR r)) ∧
      Tendsto (fun s : ℝ => gaussianDiscordRev (sigma6 r s)) atTop
        (𝓝 (2 * Real.cosh r ^ 2 * Real.log (Real.cosh r / Real.sinh r))) ∧
      Tendsto (fun s : ℝ => gaussianDiscord (sigma6 r s)) atTop
        (𝓝 (2 * Real.log (Real.cosh r / Real.sinh r)))) ∧
    (∀ σ : CM 2, IsPure σ → gaussianDiscord σ = gaussianEoF σ) := by sorry

end AdessoDattaDiscord
