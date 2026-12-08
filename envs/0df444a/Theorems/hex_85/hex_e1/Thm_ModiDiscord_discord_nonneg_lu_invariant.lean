-- Prove2me | Theorems.hex_85.hex_e1.Thm_ModiDiscord_discord_nonneg_lu_invariant
-- name    : ModiDiscord.discord_nonneg_lu_invariant
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:23:06.133511+00:00
-- url     : https://prove2.me/theorems/85e1d6bf-a9ac-5e2c-b7bf-392ea0a3d126
-- title:
--   Sec. II.A.1, properties (b)-(c) — $D(B|A)\ge0$ and $D(B|A)$ is invariant under local unitaries
-- statement:
--   For every finite-dimensional state $\rho_{AB}$ and unitaries $U_A$, $U_B$: (b) $D(B|A)\ge0$; (c) the discord $D(B|A)$ of $(U_A\otimes U_B)\rho_{AB}(U_A\otimes U_B)^\dagger$ equals that of $\rho_{AB}$. $D(B|A)$ is minimised over all finite-outcome POVMs on $A$.
--
--   Differences from the source: none.
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. II.A.1, properties (b)-(c), p. 4

import Definitions.hex_95.hex_f3.Def_ModiDiscord_Discord

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **Properties (b)-(c) of discord** (Modi et al., arXiv:1112.6238v3, Sec. II.A.1, p. 4). For every
finite-dimensional state `ρ_AB`: (b) `D(B|A) ≥ 0`; (c) `D(B|A)` is invariant under local unitaries,
`D(B|A)` of `(U_A ⊗ U_B) ρ_AB (U_A ⊗ U_B)†` equals that of `ρ_AB`. -/
theorem discord_nonneg_lu_invariant {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (U : Matrix A A ℂ) (V : Matrix B B ℂ) (hU : U ∈ Matrix.unitaryGroup A ℂ)
    (hV : V ∈ Matrix.unitaryGroup B ℂ) :
    0 ≤ discord ρ ∧ discord ((U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ) = discord ρ := by sorry

end ModiDiscord
