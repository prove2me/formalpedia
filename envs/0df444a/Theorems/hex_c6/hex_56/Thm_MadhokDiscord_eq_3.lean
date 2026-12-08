-- Prove2me | Theorems.hex_c6.hex_56.Thm_MadhokDiscord_eq_3
-- name    : MadhokDiscord.eq_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:39.268628+00:00
-- url     : https://prove2.me/theorems/c6569064-b00f-53f2-8648-1cdcfc5709b9
-- title:
--   Eq. (3) — the limits $\overline{\mathcal J}$, $\overline{\mathcal D}$ exist and $\overline{\mathcal D}(\rho_{AB})=I(\rho_{AB})-\overline{\mathcal J}(\rho_{AB})$
-- statement:
--   For every bipartite density matrix $\rho_{AB}$, the limits $\overline{\mathcal J}(\rho)=\lim_n\mathcal J(\rho^{\otimes n})/n$ and $\overline{\mathcal D}(\rho)=\lim_n\mathcal D(\rho^{\otimes n})/n$ exist and are finite (with $\rho^{\otimes n}$ bipartite as $A^n|B^n$ and collective measurements of $B^n$), and $\overline{\mathcal D}(\rho_{AB})=I(\rho_{AB})-\overline{\mathcal J}(\rho_{AB})$.
--
--   Differences from the source:
--   - reading: D̄ = lim D(ρ^{⊗n})/n ≡ I − J̄, J̄ = lim J(ρ^{⊗n})/n (limits written without comment) → ∃ J̄, J(ρ^{⊗n})/n → J̄ and D(ρ^{⊗n})/n → I(ρ) − J̄; classicalCorrReg ρ = J̄ and discordReg ρ = I(ρ) − classicalCorrReg ρ; reason: the existence of the limits is part of the definition; asserting convergence keeps the identity from being about limUnder junk values
-- source:
--   Madhok, Datta, Interpreting quantum discord through quantum state merging, arXiv:1008.4135v2, Eq., p. 2

import Definitions.hex_b5.hex_b9.Def_MadhokDiscord_Basic

open Filter Topology

namespace MadhokDiscord

/-- **Eq. (3)** (Madhok, Datta, arXiv:1008.4135v2, pp. 1-2): the limits
`J̄(ρ) = lim_n J(ρ^{⊗n})/n` and `D̄(ρ) = lim_n D(ρ^{⊗n})/n` exist (and are finite), and
`D̄(ρ_AB) = I(ρ_AB) − J̄(ρ_AB)`. -/
theorem eq_3 {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    ∃ Jbar : ℝ,
      Tendsto (fun n : ℕ => classicalCorr (tensorPow ρ n) / n) atTop (𝓝 Jbar) ∧
      Tendsto (fun n : ℕ => discord (tensorPow ρ n) / n) atTop
        (𝓝 (DattaDiscord.mutualInfo ρ - Jbar)) ∧
      classicalCorrReg ρ = Jbar ∧
      discordReg ρ = DattaDiscord.mutualInfo ρ - classicalCorrReg ρ := by sorry

end MadhokDiscord
