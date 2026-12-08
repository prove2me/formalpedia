-- Prove2me | Theorems.hex_b6.hex_e9.Thm_QMarkovRobust_eq_58
-- name    : QMarkovRobust.eq_58
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:06.383406+00:00
-- url     : https://prove2.me/theorems/b6e94a43-64cf-5c07-a16e-a98b2d4bfa6e
-- title:
--   Eq. (58) — for pure $\psi$: $\min_\tau D(\psi\|\omega[\delta,\tau])=H(q)+2\sum_jq_jE_P(\rho^{(j)}_{AC})$
-- statement:
--   Let $\psi_{ABC}$ be a pure state and fix a direct sum decomposition $\delta:B\hookrightarrow\bigoplus_{j<k}B_j$ ($\dim B_j=b_j$), an isometry $V$. Let $\hat\psi=(1\otimes V\otimes1)|\psi\rangle\langle\psi|(1\otimes V\otimes1)^\dagger$, with block weights $q_j$ and $\rho^{(j)}_{AC}=\operatorname{Tr}_{B_j}\omega^{(j)}$ the $AC$ marginals of its normalized blocks. Consider all tensor embeddings $\tau_j:B_j\hookrightarrow b^L_j\otimes b^R_j$ of every dimension. For each, $\omega[\delta,\tau]$ is Proposition 1's state for the composite isometry $(\bigoplus_j\tau_j)V$. Then
--   $$\inf_\tau D(\psi\|\omega[\delta,\tau])=H(q)+2\sum_{j:q_j\ne0}q_jE_P(\rho^{(j)}_{AC})$$
--   (bits).
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces A, B, C (p. 4) → finite index types A, B, C : Type; operators on A ⊗ B ⊗ C are complex matrices indexed by A × (B × C); reason: every finite-dimensional space is ℂ^n for a finite index set; register order A, B, C fixed for the mission
--   - encoding: S(ρ) = −Tr ρ log ρ with log the binary logarithm (p. 1) → vnEntropy ρ = −Re Tr(ρ · cfc (Real.logb 2) ρ); Real.logb 2 0 = 0 gives 0 log 0 = 0; reason: the trace is real on Hermitian operators; same value on every state
--   - encoding: D(ρ‖σ) = Tr ρ(log ρ − log σ), +∞ when supp ρ ⊄ supp σ (p. 2) → relEnt ρ σ : EReal, equal to ⊤ unless ker σ ⊆ ker ρ, otherwise Re Tr ρ(log₂ ρ − log₂ σ); reason: EReal represents +∞; ker σ ⊆ ker ρ is supp ρ ⊆ supp σ for Hermitian operators
--   - encoding: a pure state ψ_ABC → a unit vector ψ (star ψ ⬝ᵥ ψ = 1) and its density matrix pureState ψ = |ψ⟩⟨ψ|; Δ(ψ) means Delta (pureState ψ); reason: standard identification of pure states with unit vectors
--   - reading: Σ_j over all blocks, ω^(j) = (1⊗P_j)ρ(1⊗P_j)/q_j (Eq. (26)), undefined when q_j = 0 → sums run over the blocks with q_j ≠ 0; blockState is the zero operator when q_j = 0; reason: a block of zero weight carries no state and contributes nothing to (26)-(28), (36), (58)
--   - encoding: δ : B ↪ ⊕_j B_j and τ_j : B_j ↪ b^L_j ⊗ b^R_j → isometry V : B → Σ j, Fin (b j) and isometries τ j : Fin (b j) → Fin (l j) × Fin (r j), composed as Matrix.blockDiagonal' τ * V; reason: the paper's composite embedding (⊕_j τ_j)∘δ
--   - reading: min over τ → ⨅ over l r : Fin k → ℕ and isometries τ; reason: the paper's minimum is attained by Corollary 3; stating the infimum claims the same value
--   - reading: E_P(ρ^(j)_AC) with Eq. (50) → entPurif (margAC (blockState ψ̂ j)), the infimum over all purifications; reason: equal to (50) for any purification, see Corollary 3's item
-- source:
--   B. Ibinson, N. Linden, A. Winter, Robustness of quantum Markov chains, arXiv:quant-ph/0611057v1, Eq. (58), p. 10

import Mathlib
import Definitions.hex_84.hex_2b.Def_QMarkovRobust_EntPurif

namespace QMarkovRobust

/-- Ibinson, Linden, Winter, arXiv:quant-ph/0611057v1, Eq. (58) (PDF p. 10). Let `ψ_ABC` be a
pure state and fix a direct sum decomposition `δ : B ↪ ⊕_{j<k} B_j` (`dim B_j = b j`), an
isometry `V`. With `ψ̂ = (1 ⊗ V ⊗ 1) |ψ⟩⟨ψ| (1 ⊗ V ⊗ 1)†`, `q_j` its block weights and
`ρ^(j)_AC = Tr_{B_j} ω^(j)` the `AC` marginals of its normalized blocks: the infimum over all
tensor embeddings `τ_j : B_j ↪ b^L_j ⊗ b^R_j` of `D(ψ‖ω[δ,τ])` (Proposition 1 for the composite
isometry `(⊕_j τ_j) V`) equals `H(q) + 2 Σ_{j : q_j ≠ 0} q_j E_P(ρ^(j)_AC)`. Bits throughout. -/
theorem eq_58 {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ψ : A × B × C → ℂ) (hψ : IsUnitVec ψ)
    {k : ℕ} (b : Fin k → ℕ) (V : Matrix (Σ j : Fin k, Fin (b j)) B ℂ) (hV : IsIsometry V) :
    (⨅ (l : Fin k → ℕ) (r : Fin k → ℕ)
        (τ : (j : Fin k) → Matrix (Fin (l j) × Fin (r j)) (Fin (b j)) ℂ)
        (_ : ∀ j, IsIsometry (τ j)),
        relEnt (embed (1 : Matrix A A ℂ) (Matrix.blockDiagonal' τ * V) (1 : Matrix C C ℂ)
            (pureState ψ))
          (omegaDT (embed (1 : Matrix A A ℂ) (Matrix.blockDiagonal' τ * V) (1 : Matrix C C ℂ)
            (pureState ψ)))) =
      ((shannon (blockWeight (embed (1 : Matrix A A ℂ) V (1 : Matrix C C ℂ) (pureState ψ))) : ℝ)
          : EReal) +
        2 * ∑ j ∈ Finset.univ.filter
            (fun j => blockWeight (embed (1 : Matrix A A ℂ) V (1 : Matrix C C ℂ) (pureState ψ)) j
              ≠ 0),
          ((blockWeight (embed (1 : Matrix A A ℂ) V (1 : Matrix C C ℂ) (pureState ψ)) j : ℝ)
              : EReal) *
            entPurif (margAC (blockState
              (embed (1 : Matrix A A ℂ) V (1 : Matrix C C ℂ) (pureState ψ)) j)) := by sorry

end QMarkovRobust
