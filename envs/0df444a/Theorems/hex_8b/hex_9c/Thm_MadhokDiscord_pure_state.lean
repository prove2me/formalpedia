-- Prove2me | Theorems.hex_8b.hex_9c.Thm_MadhokDiscord_pure_state
-- name    : MadhokDiscord.pure_state
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:50.415016+00:00
-- url     : https://prove2.me/theorems/8b9c8a8c-036c-5185-b0c6-12cb654512e7
-- title:
--   Pure states — $S(A|B)=-S(A)\le0$, $\mathcal D=S(\rho_A)$, and zero post-measurement cost
-- statement:
--   For every pure state $\rho_{AB}=|\psi\rangle\langle\psi|$ ($\|\psi\|=1$): $S(A|B)=S(A)-I(A:B)=-S(A)\le0$; the discord reduces to the entanglement, $\mathcal D(\rho_{AB})=S(\rho_A)$; and for every rank-one POVM on $B$ the post-measurement merging cost is $S(A'|B')=0$, so the mark-up is $S(A'|B')-S(A|B)=S(\rho_A)=-S(A|B)$.
--
--   Differences from the source:
--   - reading: 'the post measurement state merging of the state of A with that of B occurs at zero cost' → condEntropy (postMeas ρ M) = 0 for every rank-one POVM M (DattaDiscord.IsRankOnePOVM); reason: a coarse POVM leaves mixed ρ_{A|j} and positive cost; the paper's measurements are rank one after its reduction (pp. 1, 3)
--   - encoding: 'entanglement' of a pure state → S(ρ_A) = vnEntropy (traceRight ρ); reason: the entanglement of a pure state is its entanglement entropy
-- source:
--   Madhok, Datta, Interpreting quantum discord through quantum state merging, arXiv:1008.4135v2, Pure states, p. 3

import Definitions.hex_b5.hex_b9.Def_MadhokDiscord_Basic
import Definitions.hex_b5.hex_84.Def_DattaDiscord_IsRankOnePOVM

namespace MadhokDiscord

/-- **Pure states** (Madhok, Datta, arXiv:1008.4135v2, p. 3): for `ρ_AB = |ψ⟩⟨ψ|`,
`S(A|B) = S(A) − I(A:B) = −S(A) ≤ 0`; discord reduces to the entanglement `S(ρ_A)`; and after any
rank-one measurement of `B` the merging cost `S(A′|B′)` is zero, so the mark-up is
`S(A′|B′) − S(A|B) = S(ρ_A) = −S(A|B)`. -/
theorem pure_state {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ψ : EuclideanSpace ℂ (A × B)) (hψ : ‖ψ‖ = 1) :
    condEntropy (QAlgorithms.pureDensity ψ) =
      QAlgorithms.vnEntropy (QAlgorithms.traceRight (QAlgorithms.pureDensity ψ)) -
        DattaDiscord.mutualInfo (QAlgorithms.pureDensity ψ) ∧
    condEntropy (QAlgorithms.pureDensity ψ) =
      -QAlgorithms.vnEntropy (QAlgorithms.traceRight (QAlgorithms.pureDensity ψ)) ∧
    condEntropy (QAlgorithms.pureDensity ψ) ≤ 0 ∧
    discord (QAlgorithms.pureDensity ψ) =
      QAlgorithms.vnEntropy (QAlgorithms.traceRight (QAlgorithms.pureDensity ψ)) ∧
    ∀ (n : ℕ) (M : Fin n → Matrix B B ℂ), DattaDiscord.IsRankOnePOVM M →
      condEntropy (postMeas (QAlgorithms.pureDensity ψ) M) = 0 ∧
      condEntropy (postMeas (QAlgorithms.pureDensity ψ) M) -
          condEntropy (QAlgorithms.pureDensity ψ) =
        QAlgorithms.vnEntropy (QAlgorithms.traceRight (QAlgorithms.pureDensity ψ)) := by sorry

end MadhokDiscord
