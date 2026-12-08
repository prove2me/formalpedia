-- Prove2me | Theorems.hex_d5.hex_a7.Thm_MadhokDiscord_discord_subadditive
-- name    : MadhokDiscord.discord_subadditive
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:47.591463+00:00
-- url     : https://prove2.me/theorems/d5a7f8ee-21ca-56dd-a596-4a7fc5ff84a6
-- title:
--   Subadditivity of discord — $\mathcal D(\rho\otimes\sigma)\le\mathcal D(\rho)+\mathcal D(\sigma)$
-- statement:
--   For bipartite density matrices $\rho$ on $A_1B_1$ and $\sigma$ on $A_2B_2$, $\mathcal D(\rho\otimes\sigma)\le\mathcal D(\rho)+\mathcal D(\sigma)$, where $\rho\otimes\sigma$ is the bipartite state of $A_1A_2|B_1B_2$ measured (collectively) on $B_1B_2$.
--
--   Differences from the source:
--   - reading: 'quantum discord is subadditive' → discord (tensor2 ρ σ) ≤ discord ρ + discord σ, tensor2 grouping A₁A₂ | B₁B₂; reason: the paper does not write the bipartition; discord of a joint state is measured on the joint receiving party B₁B₂
-- source:
--   Madhok, Datta, Interpreting quantum discord through quantum state merging, arXiv:1008.4135v2, Subadditivity of discord, p. 2

import Definitions.hex_b5.hex_b9.Def_MadhokDiscord_Basic

namespace MadhokDiscord

/-- **Subadditivity of discord** (Madhok, Datta, arXiv:1008.4135v2, p. 2): for bipartite density
matrices `ρ` on `A₁B₁` and `σ` on `A₂B₂`, `D(ρ ⊗ σ) ≤ D(ρ) + D(σ)`, with `ρ ⊗ σ` bipartite as
`A₁A₂ | B₁B₂` and measured (collectively) on `B₁B₂`. -/
theorem discord_subadditive {A₁ B₁ A₂ B₂ : Type*} [Fintype A₁] [DecidableEq A₁] [Fintype B₁]
    [DecidableEq B₁] [Fintype A₂] [DecidableEq A₂] [Fintype B₂] [DecidableEq B₂]
    (ρ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) (σ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (hσ : QAlgorithms.IsDensityMatrix σ) :
    discord (tensor2 ρ σ) ≤ discord ρ + discord σ := by sorry

end MadhokDiscord
