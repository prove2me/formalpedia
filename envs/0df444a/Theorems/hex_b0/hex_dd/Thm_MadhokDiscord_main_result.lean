-- Prove2me | Theorems.hex_b0.hex_dd.Thm_MadhokDiscord_main_result
-- name    : MadhokDiscord.main_result
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:47.848837+00:00
-- url     : https://prove2.me/theorems/b0dd7295-9d07-5b95-af48-d3e2da495d0d
-- title:
--   Main result — discord is the minimal mark-up in the cost of state merging: $\mathcal D=I(A:B)-\max I(A':B')=\min[S(A'|B')-S(A|B)]$, and per copy $\to\overline{\mathcal D}$
-- statement:
--   For every finite-dimensional bipartite density matrix $\rho_{AB}$, with measurements made on $B$ (POVMs with any finite number of outcomes) and $\rho'$ the post-measurement state:
--   (a) $\mathcal D(\rho)=I(A:B)-\max_{\{\Pi\}}I(A':B')$: every POVM has $I(A':B')\le I(A:B)-\mathcal D(\rho)$, with equality for some POVM;
--   (b) $\mathcal D(\rho)=\min_{\{\Pi\}}\big[S(A'|B')-S(A|B)\big]$: every POVM has $S(A'|B')-S(A|B)\ge\mathcal D(\rho)$, with equality for some POVM, so the minimal mark-up in the cost of state merging equals $\mathcal D(\rho)$;
--   (c) for $\rho^{\otimes n}$ (bipartite as $A^n|B^n$, collective measurements of $B^n$), $\mathcal D(\rho^{\otimes n})/n$ and the per-copy minimal mark-up of $\rho^{\otimes n}$ converge to the same limit, the regularized discord $\overline{\mathcal D}(\rho)$ of Eq. (3).
--
--   The operational meaning of $S(A|B)$ as the cost of state merging is quoted from refs. [16, 17] and is not formalized.
--
--   Differences from the source:
--   - reading: 'we seek to maximize I(A′ : B′)'; 'the minimum possible increase in the cost of quantum communication' → a bound for every POVM together with a POVM attaining it; reason: max and min are attained optima; stating both halves avoids sSup/sInf junk values
--   - reading: ρ′_AB = Σ_j p_j ρ_{A|j} ⊗ π_j with {π_j} 'orthogonal projectors resulting from a Neumark extension' → postMeas ρ M = Σ_j Tr_B((I_A ⊗ M_j)ρ) ⊗ |j⟩⟨j| on A × Fin n (rank-one register projectors |j⟩⟨j|, no division by p_j); reason: with higher-rank π_j the state is not normalized and S(B′) = H(p) in Eq. (9) fails; p_j ρ_{A|j} = Tr_B((I⊗M_j)ρ) also for p_j = 0
--   - reading: D of Eq. (2), whose second line prints S(ρ_A) − S(ρ_AB) + min S̃ → discord ρ = I(ρ) − J(ρ), the first line of Eq. (2); reason: the two printed lines disagree; I − J expands to S(ρ_B) − S(ρ_AB) + min S̃, which is also the paper's own p. 3 form D = S(A′|B′) − S(A|B)
--   - reading: 'The end product of our information theoretic task is the regularized form of quantum discord' → ∃ L, D(ρ^{⊗n})/n → L, minMarkup(ρ^{⊗n})/n → L and discordReg ρ = L; reason: the per-copy limit of the minimal mark-up is D̄ of Eq. (3); existence of the limit is asserted
-- source:
--   Madhok, Datta, Interpreting quantum discord through quantum state merging, arXiv:1008.4135v2, Main result, p. 3

import Definitions.hex_b5.hex_b9.Def_MadhokDiscord_Basic

open Filter Topology

namespace MadhokDiscord

/-- **Main result** (Madhok, Datta, arXiv:1008.4135v2, p. 3): quantum discord is the minimal
mark-up in the cost of state merging caused by a measurement of `B`.

For every density matrix `ρ` on `A ⊗ B` (measurement on `B`, POVMs with any finite number of
outcomes, `ρ′ = postMeas ρ M` the post-measurement state with its outcome register):
(a) `D(ρ) = I(A:B) − max_Π I(A′:B′)`: every POVM has `I(A′:B′) ≤ I(A:B) − D(ρ)`, with equality for
some POVM;
(b) `D(ρ) = min_Π [S(A′|B′) − S(A|B)]`: every POVM has `S(A′|B′) − S(A|B) ≥ D(ρ)`, with equality for
some POVM, so the minimal mark-up `minMarkup ρ` equals `D(ρ)`;
(c) for `ρ^{⊗n}` (bipartite as `A^n | B^n`, collective measurements of `B^n`) the per-copy discord
and the per-copy minimal mark-up converge to the same limit, which is the regularized discord
`D̄(ρ)` of Eq. (3). -/
theorem main_result {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    -- (a) D = I(A:B) − max I(A′:B′)
    ((∀ (n : ℕ) (M : Fin n → Matrix B B ℂ), QAlgorithms.IsPOVM M →
        DattaDiscord.mutualInfo (postMeas ρ M) ≤ DattaDiscord.mutualInfo ρ - discord ρ) ∧
      ∃ (n : ℕ) (M : Fin n → Matrix B B ℂ), QAlgorithms.IsPOVM M ∧
        discord ρ = DattaDiscord.mutualInfo ρ - DattaDiscord.mutualInfo (postMeas ρ M)) ∧
    -- (b) D = min [S(A′|B′) − S(A|B)]
    ((∀ (n : ℕ) (M : Fin n → Matrix B B ℂ), QAlgorithms.IsPOVM M →
        discord ρ ≤ condEntropy (postMeas ρ M) - condEntropy ρ) ∧
      (∃ (n : ℕ) (M : Fin n → Matrix B B ℂ), QAlgorithms.IsPOVM M ∧
        discord ρ = condEntropy (postMeas ρ M) - condEntropy ρ) ∧
      minMarkup ρ = discord ρ) ∧
    -- (c) the per-copy minimal mark-up of ρ^{⊗n} converges to D̄(ρ)
    ∃ L : ℝ, Tendsto (fun n : ℕ => discord (tensorPow ρ n) / n) atTop (𝓝 L) ∧
      Tendsto (fun n : ℕ => minMarkup (tensorPow ρ n) / n) atTop (𝓝 L) ∧
      discordReg ρ = L := by sorry

end MadhokDiscord
