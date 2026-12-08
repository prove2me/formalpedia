-- Prove2me | Theorems.hex_9e.hex_5d.Thm_MadhokDiscord_eq_9
-- name    : MadhokDiscord.eq_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:47.584177+00:00
-- url     : https://prove2.me/theorems/9e5d47fd-a842-5f0f-97ba-be7e97d4929a
-- title:
--   Eq. (9) — post-measurement marginals $\rho'_A=\rho_A$, $\rho'_B=\sum_jp_j\pi_j$ and $I(A':B')=S(A)-\sum_jp_jS(\rho_{A|j})$
-- statement:
--   Let $\rho_{AB}$ be a density matrix and $\{\Pi_j\}_{j<n}$ any POVM on $B$, with $p_j=\mathrm{Tr}((I\otimes\Pi_j)\rho)$ and $\rho_{A|j}=\mathrm{Tr}_B((I\otimes\Pi_j)\rho)/p_j$. The post-measurement state $\rho'_{AB'}=\sum_jp_j\rho_{A|j}\otimes|j\rangle\langle j|$ satisfies
--   $\rho'_A=\sum_jp_j\rho_{A|j}=\rho_A$, $\rho'_{B'}=\sum_jp_j|j\rangle\langle j|$, $S(B')=H(p)$, $S(A',B')=H(p)+\sum_jp_jS(\rho_{A|j})$, and
--   $$I(A':B')=S(A)-\sum_jp_jS(\rho_{A|j}).\qquad(9)$$
--
--   Differences from the source:
--   - reading: ρ′_AB = Σ_j p_j ρ_{A|j} ⊗ π_j with {π_j} 'orthogonal projectors resulting from a Neumark extension' → postMeas ρ M = Σ_j Tr_B((I_A ⊗ M_j)ρ) ⊗ |j⟩⟨j| on A × Fin n (rank-one register projectors |j⟩⟨j|, no division by p_j); reason: with higher-rank π_j the state is not normalized and S(B′) = H(p) in Eq. (9) fails; p_j ρ_{A|j} = Tr_B((I⊗M_j)ρ) also for p_j = 0
-- source:
--   Madhok, Datta, Interpreting quantum discord through quantum state merging, arXiv:1008.4135v2, Eq., p. 3

import Definitions.hex_b5.hex_b9.Def_MadhokDiscord_Basic

namespace MadhokDiscord

/-- **Eq. (9)** (Madhok, Datta, arXiv:1008.4135v2, p. 3): measuring `B` of `ρ_AB` with a POVM
`{Π_j}` gives `ρ′_{AB′} = Σ_j p_j ρ_{A|j} ⊗ |j⟩⟨j|`, with marginals
`ρ′_A = Σ_j p_j ρ_{A|j} = ρ_A` and `ρ′_{B′} = Σ_j p_j |j⟩⟨j|`; hence `S(B′) = H(p)`,
`S(A′,B′) = H(p) + Σ_j p_j S(ρ_{A|j})` and `I(A′:B′) = S(A) − Σ_j p_j S(ρ_{A|j})`
(`p_j = Tr((I⊗Π_j)ρ)`, `ρ_{A|j} = Tr_B((I⊗Π_j)ρ)/p_j`, `H` the Shannon entropy in bits). -/
theorem eq_9 {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    {n : ℕ} (M : Fin n → Matrix B B ℂ) (hM : QAlgorithms.IsPOVM M) :
    postMeas ρ M = ∑ j, (DattaDiscord.outcomeProb ρ (M j) : ℂ) •
      Matrix.kronecker (DattaDiscord.condState ρ (M j)) (Matrix.single j j (1 : ℂ)) ∧
    QAlgorithms.traceRight (postMeas ρ M) =
      ∑ j, (DattaDiscord.outcomeProb ρ (M j) : ℂ) • DattaDiscord.condState ρ (M j) ∧
    QAlgorithms.traceRight (postMeas ρ M) = QAlgorithms.traceRight ρ ∧
    QAlgorithms.traceLeft (postMeas ρ M) =
      Matrix.diagonal (fun j => (DattaDiscord.outcomeProb ρ (M j) : ℂ)) ∧
    QAlgorithms.vnEntropy (QAlgorithms.traceLeft (postMeas ρ M)) =
      shannon2 (fun j => DattaDiscord.outcomeProb ρ (M j)) ∧
    QAlgorithms.vnEntropy (postMeas ρ M) =
      shannon2 (fun j => DattaDiscord.outcomeProb ρ (M j)) + DattaDiscord.measuredCondEntropy ρ M ∧
    DattaDiscord.mutualInfo (postMeas ρ M) =
      QAlgorithms.vnEntropy (QAlgorithms.traceRight ρ) - DattaDiscord.measuredCondEntropy ρ M := by sorry

end MadhokDiscord
