-- Prove2me | Theorems.hex_d0.hex_b1.Thm_MadhokDiscord_discord_not_additive
-- name    : MadhokDiscord.discord_not_additive
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:19.379075+00:00
-- url     : https://prove2.me/theorems/d0b1c426-caa4-5fea-a647-6b3b25e71b7e
-- title:
--   Non-additivity of discord — additivity of $\mathcal D$ is equivalent to that of $E_F$, and $\mathcal D$ is not additive
-- statement:
--   (a) Discord is additive, $\mathcal D(\rho\otimes\sigma)=\mathcal D(\rho)+\mathcal D(\sigma)$ for all finite-dimensional bipartite density matrices $\rho,\sigma$, if and only if the entanglement of formation is additive, $E_F(\rho\otimes\sigma)=E_F(\rho)+E_F(\sigma)$ for all of them ($\rho\otimes\sigma$ bipartite as $A_1A_2|B_1B_2$).
--   (b) Discord is not additive: there are finite-dimensional bipartite density matrices $\rho,\sigma$ with $\mathcal D(\rho\otimes\sigma)\ne\mathcal D(\rho)+\mathcal D(\sigma)$.
--
--   Differences from the source:
--   - encoding: all finite-dimensional bipartite states → states on Fin d₁ × Fin d₂ for all dimensions d₁, d₂ (and Fin d₃ × Fin d₄); reason: every finite-dimensional system is Fin d up to relabeling, and discord and E_F are invariant under relabeling; quantifying over Fin d avoids quantifying over universes
-- source:
--   Madhok, Datta, Interpreting quantum discord through quantum state merging, arXiv:1008.4135v2, Non-additivity of discord, p. 2

import Definitions.hex_77.hex_eb.Def_MadhokDiscord_Entanglement

namespace MadhokDiscord

/-- **Non-additivity of discord** (Madhok, Datta, arXiv:1008.4135v2, p. 2):
(a) discord is additive, `D(ρ ⊗ σ) = D(ρ) + D(σ)` for all finite-dimensional bipartite density
matrices `ρ, σ`, if and only if the entanglement of formation is additive,
`E_F(ρ ⊗ σ) = E_F(ρ) + E_F(σ)` for all of them (`ρ ⊗ σ` bipartite as `A₁A₂ | B₁B₂`);
(b) discord is not additive: some pair has `D(ρ ⊗ σ) ≠ D(ρ) + D(σ)`.
Systems are `Fin d` for dimensions `d`. -/
theorem discord_not_additive :
    ((∀ (d₁ d₂ d₃ d₄ : ℕ) (ρ : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ)
        (σ : Matrix (Fin d₃ × Fin d₄) (Fin d₃ × Fin d₄) ℂ),
        QAlgorithms.IsDensityMatrix ρ → QAlgorithms.IsDensityMatrix σ →
        discord (tensor2 ρ σ) = discord ρ + discord σ) ↔
      (∀ (d₁ d₂ d₃ d₄ : ℕ) (ρ : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ)
        (σ : Matrix (Fin d₃ × Fin d₄) (Fin d₃ × Fin d₄) ℂ),
        QAlgorithms.IsDensityMatrix ρ → QAlgorithms.IsDensityMatrix σ →
        EoF (tensor2 ρ σ) = EoF ρ + EoF σ)) ∧
    ∃ (d₁ d₂ d₃ d₄ : ℕ) (ρ : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ)
      (σ : Matrix (Fin d₃ × Fin d₄) (Fin d₃ × Fin d₄) ℂ),
      QAlgorithms.IsDensityMatrix ρ ∧ QAlgorithms.IsDensityMatrix σ ∧
      discord (tensor2 ρ σ) ≠ discord ρ + discord σ := by sorry

end MadhokDiscord
