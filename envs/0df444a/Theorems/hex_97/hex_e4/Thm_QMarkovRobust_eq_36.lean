-- Prove2me | Theorems.hex_97.hex_e4.Thm_QMarkovRobust_eq_36
-- name    : QMarkovRobust.eq_36
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:28.20636+00:00
-- url     : https://prove2.me/theorems/97e4683b-c081-56cb-a7c5-3ed285113285
-- title:
--   Eq. (36) — $D(\rho\|\omega[\delta,\tau])=D(\rho\|\omega[\delta])+\sum_jq_jI(Ab^L_j:b^R_jC)_{\omega^{(j)}}$
-- statement:
--   In the setting of Proposition 1 ($\hat\rho=(1\otimes W\otimes1)\rho(1\otimes W\otimes1)^\dagger$ for a state $\rho_{ABC}$ and an isometry $W:B\to\bigoplus_jb^L_j\otimes b^R_j$), let $\omega[\delta]$ be the pinching of $\hat\rho$ onto the blocks (Eq. (26)). Then
--   $$D(\hat\rho\|\omega[\delta,\tau])=D(\hat\rho\|\omega[\delta])+D(\omega[\delta]\|\omega[\delta,\tau]),$$
--   $$D(\omega[\delta]\|\omega[\delta,\tau])=\sum_{j:q_j\ne0}q_j\,I(Ab^L_j:b^R_jC)_{\omega^{(j)}}.$$
--   Entropies are in bits.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces A, B, C (p. 4) → finite index types A, B, C : Type; operators on A ⊗ B ⊗ C are complex matrices indexed by A × (B × C); reason: every finite-dimensional space is ℂ^n for a finite index set; register order A, B, C fixed for the mission
--   - encoding: S(ρ) = −Tr ρ log ρ with log the binary logarithm (p. 1) → vnEntropy ρ = −Re Tr(ρ · cfc (Real.logb 2) ρ); Real.logb 2 0 = 0 gives 0 log 0 = 0; reason: the trace is real on Hermitian operators; same value on every state
--   - encoding: D(ρ‖σ) = Tr ρ(log ρ − log σ), +∞ when supp ρ ⊄ supp σ (p. 2) → relEnt ρ σ : EReal, equal to ⊤ unless ker σ ⊆ ker ρ, otherwise Re Tr ρ(log₂ ρ − log₂ σ); reason: EReal represents +∞; ker σ ⊆ ker ρ is supp ρ ⊆ supp σ for Hermitian operators
--   - encoding: a direct sum decomposition δ : B ↪ B̂ = ⊕_j B_j with tensor embeddings τ_j : B_j ↪ b^L_j ⊗ b^R_j (p. 5) → one isometry W : B → BHat l r = Σ j : Fin k, Fin (l j) × Fin (r j); the block projection P_j keeps the coordinates with first component j; reason: δ and τ enter only through the composite (⊕_j τ_j)∘δ, which is such an isometry, and every such W arises (δ = W, τ_j = id); the paper notes the τ_j may be taken unitary (p. 5)
--   - encoding: ρ regarded on A B̂ C with 1_AC ⊗ P_j (Proposition 1, p. 6) → ρ̂ = embed 1 W 1 ρ = (1_A ⊗ W ⊗ 1_C) ρ (1_A ⊗ W ⊗ 1_C)†; reason: the paper's ρ on A B̂ C; A and C are not enlarged in Proposition 1
--   - reading: Σ_j over all blocks, ω^(j) = (1⊗P_j)ρ(1⊗P_j)/q_j (Eq. (26)), undefined when q_j = 0 → sums run over the blocks with q_j ≠ 0; blockState is the zero operator when q_j = 0; reason: a block of zero weight carries no state and contributes nothing to (26)-(28), (36), (58)
--   - reading: ω[δ] written in (26) as ⊕_j q_j ω^(j) in the blocks b^L_j ⊗ b^R_j → omegaDelta ρ̂, the pinching, on the same space A × B̂ × C as ω[δ,τ]; reason: the relative entropies in (36) compare operators on one space
-- source:
--   B. Ibinson, N. Linden, A. Winter, Robustness of quantum Markov chains, arXiv:quant-ph/0611057v1, Eq. (36), p. 7

import Mathlib
import Definitions.hex_46.hex_d8.Def_QMarkovRobust_Blocks

namespace QMarkovRobust

/-- Ibinson, Linden, Winter, arXiv:quant-ph/0611057v1, Eq. (36) (PDF p. 7). In the setting of
Proposition 1 (`ρ̂ = (1 ⊗ W ⊗ 1) ρ (1 ⊗ W ⊗ 1)†` for an isometry `W : B → ⊕_j b^L_j ⊗ b^R_j`),
with `ω[δ]` the pinching of `ρ̂` onto the blocks (Eq. (26)):
`D(ρ̂‖ω[δ,τ]) = D(ρ̂‖ω[δ]) + D(ω[δ]‖ω[δ,τ])` and
`D(ω[δ]‖ω[δ,τ]) = Σ_{j : q_j ≠ 0} q_j I(A b^L_j : b^R_j C)_{ω^(j)}`. Bits throughout. -/
theorem eq_36 {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    {k : ℕ} (l r : Fin k → ℕ) (W : Matrix (BHat l r) B ℂ) (hW : IsIsometry W) :
    relEnt (embed (1 : Matrix A A ℂ) W (1 : Matrix C C ℂ) ρ)
        (omegaDT (embed (1 : Matrix A A ℂ) W (1 : Matrix C C ℂ) ρ)) =
      relEnt (embed (1 : Matrix A A ℂ) W (1 : Matrix C C ℂ) ρ)
          (omegaDelta (embed (1 : Matrix A A ℂ) W (1 : Matrix C C ℂ) ρ)) +
        relEnt (omegaDelta (embed (1 : Matrix A A ℂ) W (1 : Matrix C C ℂ) ρ))
          (omegaDT (embed (1 : Matrix A A ℂ) W (1 : Matrix C C ℂ) ρ)) ∧
    relEnt (omegaDelta (embed (1 : Matrix A A ℂ) W (1 : Matrix C C ℂ) ρ))
        (omegaDT (embed (1 : Matrix A A ℂ) W (1 : Matrix C C ℂ) ρ)) =
      ((∑ j ∈ Finset.univ.filter
            (fun j => blockWeight (embed (1 : Matrix A A ℂ) W (1 : Matrix C C ℂ) ρ) j ≠ 0),
          blockWeight (embed (1 : Matrix A A ℂ) W (1 : Matrix C C ℂ) ρ) j *
            mutualInfo (asLR (blockState (embed (1 : Matrix A A ℂ) W (1 : Matrix C C ℂ) ρ) j))
          : ℝ) : EReal) := by sorry

end QMarkovRobust
