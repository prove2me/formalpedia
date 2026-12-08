-- Prove2me | Theorems.hex_63.hex_75.Thm_ModiDiscord_zero_discord_iff_cq
-- name    : ModiDiscord.zero_discord_iff_cq
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:29:23.729532+00:00
-- url     : https://prove2.me/theorems/6375fdcf-49b2-53d0-9913-e6d32b4e4a3a
-- title:
--   Sec. IV.A, Eq. (73) — $D(B|A)=0$ iff $\rho_{AB}=\sum_ap_a\Pi_a\otimes\rho_{B|a}$ iff $\rho$ is invariant under a dephasing of $A$; then the projective measurement is optimal
-- statement:
--   For every finite-dimensional state $\rho_{AB}$: $D(B|A)=0$ iff $\rho_{AB}=\sum_ap_a\Pi_a\otimes\rho_{B|a}$ for a complete set of rank-one orthogonal projectors $\{\Pi_a\}$ on $A$ (Eq. (73)); iff $\rho=\sum_a(\Pi_a\otimes1)\rho(\Pi_a\otimes1)$ for such a set (the dephasing channel); and for every such $\{\Pi_a\}$ the projective measurement attains $J(B|A)$: $S(B)-\sum_ap_aS(\rho_{B|a})=J(B|A)$.
--
--   Differences from the source:
--   - encoding: a complete set of rank-one orthogonal projectors Π_a with Σ Π_a = 1 → published IsClassicalQuantum: an orthonormal family e (complete or not) with probabilities and states; reason: an orthonormal family extends to a basis with zero weights; same states
--   - reading: 'when discord is zero the measurement that minimizes it is a complete set of projections' → for every basis leaving ρ invariant under dephasing, the projective measurement attains J(B|A); reason: existence of such a basis is the second clause
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. IV.A, Eq. (73) (zero-discord characterization), p. 25

import Definitions.hex_95.hex_f3.Def_ModiDiscord_Discord

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **Zero-discord states** (Modi et al., arXiv:1112.6238v3, Sec. IV.A, Eq. (73), p. 25). For every
finite-dimensional state `ρ_AB`: `D(B|A) = 0` iff `ρ_AB = Σ_a p_a Π_a ⊗ ρ_{B|a}` for a complete set
of rank-one orthogonal projectors `{Π_a}` on `A` (a classical-quantum state), iff `ρ` is invariant
under the dephasing channel `ρ ↦ Σ_a (Π_a ⊗ 1) ρ (Π_a ⊗ 1)` of some basis; and for such a basis the
projective measurement `{Π_a}` attains `J(B|A)` (so it minimises the discord). -/
theorem zero_discord_iff_cq {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    (discord ρ = 0 ↔ NoLocalBroadcast.Broadcast.IsClassicalQuantum ρ) ∧
    (discord ρ = 0 ↔ ∃ e : OrthonormalBasis A ℂ (EuclideanSpace ℂ A), dephaseA e ρ = ρ) ∧
    (∀ e : OrthonormalBasis A ℂ (EuclideanSpace ℂ A), dephaseA e ρ = ρ →
        QAlgorithms.vnEntropy (QAlgorithms.traceLeft ρ) - measCondEntropy ρ (basisProj e) =
          classicalCorr ρ) := by sorry

end ModiDiscord
