-- Prove2me | Theorems.hex_a2.hex_39.Thm_QMarkovRobust_theorem_2
-- name    : QMarkovRobust.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:27.232133+00:00
-- url     : https://prove2.me/theorems/a2399f3b-7c67-51ae-8e9d-f25bf9b080e7
-- title:
--   Theorem 2 — $\Delta(\rho)$ is attained with $\le d_B^2$ blocks of local dimension $\le d_B$, is a minimum, and is continuous
-- statement:
--   For every state $\rho_{ABC}$, with $d_B=\dim B$:
--
--   1. The infimum $\Delta(\rho)$ of Eq. (25) is achieved on a decomposition $B\hookrightarrow\hat B=\bigoplus_{j=1}^kb^L_j\otimes b^R_j$ with $k\le d_B^2$ and $\dim b^L_j,\dim b^R_j\le d_B$, without enlarging $A$ or $C$. There is a Markov state $\bigoplus_jp_j\mu^{(j)}_{Ab^L_j}\otimes\mu^{(j)}_{b^R_jC}$ on $A\hat BC$ whose relative entropy to the embedded $\rho$ equals $\Delta(\rho)$.
--   2. In particular the infimum is a minimum, and $\Delta(\rho)<+\infty$.
--   3. $\rho\mapsto\Delta(\rho)$ is continuous on the states of $ABC$.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces A, B, C (p. 4) → finite index types A, B, C : Type; operators on A ⊗ B ⊗ C are complex matrices indexed by A × (B × C); reason: every finite-dimensional space is ℂ^n for a finite index set; register order A, B, C fixed for the mission
--   - encoding: S(ρ) = −Tr ρ log ρ with log the binary logarithm (p. 1) → vnEntropy ρ = −Re Tr(ρ · cfc (Real.logb 2) ρ); Real.logb 2 0 = 0 gives 0 log 0 = 0; reason: the trace is real on Hermitian operators; same value on every state
--   - encoding: D(ρ‖σ) = Tr ρ(log ρ − log σ), +∞ when supp ρ ⊄ supp σ (p. 2) → relEnt ρ σ : EReal, equal to ⊤ unless ker σ ⊆ ker ρ, otherwise Re Tr ρ(log₂ ρ − log₂ σ); reason: EReal represents +∞; ker σ ⊆ ker ρ is supp ρ ⊆ supp σ for Hermitian operators
--   - encoding: infimum over Markov states µ on all finite-dimensional extensions Â ⊇ A, B̂ ⊇ B, Ĉ ⊇ C, ρ carried along the embeddings (Eq. (25), p. 5) → Delta ρ = ⨅ over a b c : ℕ, isometries V_A : A → ℂ^a, V_B : B → ℂ^b, V_C : C → ℂ^c and Markov µ on Fin a × Fin b × Fin c of relEnt ((V_A ⊗ V_B ⊗ V_C) ρ (V_A ⊗ V_B ⊗ V_C)†) µ, in EReal; reason: every finite-dimensional extension with its isometric embedding is unitarily equivalent to some ℂ^n with an isometry, and D is unitarily invariant; dimensions are unbounded as in the paper
--   - encoding: a direct sum decomposition δ : B ↪ B̂ = ⊕_j B_j with tensor embeddings τ_j : B_j ↪ b^L_j ⊗ b^R_j (p. 5) → one isometry W : B → BHat l r = Σ j : Fin k, Fin (l j) × Fin (r j); the block projection P_j keeps the coordinates with first component j; reason: δ and τ enter only through the composite (⊕_j τ_j)∘δ, which is such an isometry, and every such W arises (δ = W, τ_j = id); the paper notes the τ_j may be taken unitary (p. 5)
--   - reading: 'achieved on a decomposition' (Theorem 2), with p. 5 ('w.l.o.g. A = Â and C = Ĉ') and the remark after Eq. (36) → ∃ k ≤ d_B², l r with l j, r j ≤ d_B, an isometry W : B → BHat l r, a probability vector p and states μL j, μR j (where p j > 0) such that blockMarkov p μL μR is Markov and relEnt ((1 ⊗ W ⊗ 1) ρ (1 ⊗ W ⊗ 1)†) (blockMarkov p μL μR) = Δ ρ; reason: the minimiser is a Markov state of the block form (24) for that decomposition, on A B̂ C
--   - encoding: 'the infimum is actually a minimum' → attainment in clause (i) together with Delta ρ ≠ ⊤; reason: a minimum of the paper's real-valued function; finiteness excludes the EReal value +∞
--   - encoding: Δ(ρ) is a continuous function of ρ → ContinuousOn Delta {σ | IsDensityMatrix σ}, with EReal's order topology on values; reason: continuity on the state space, the paper's domain; Δ is finite there by clause (ii)
-- source:
--   B. Ibinson, N. Linden, A. Winter, Robustness of quantum Markov chains, arXiv:quant-ph/0611057v1, Theorem 2, p. 7

import Mathlib
import Definitions.hex_2d.hex_9e.Def_QMarkovRobust_Delta
import Definitions.hex_46.hex_d8.Def_QMarkovRobust_Blocks
import Definitions.hex_40.hex_4b.Def_QMarkovRobust_Classical

namespace QMarkovRobust

/-- Ibinson, Linden, Winter, arXiv:quant-ph/0611057v1, Theorem 2 (PDF p. 7), with p. 5 and the
remark after Eq. (36). For every state `ρ_ABC` (`d_B = dim B`):
(i) the infimum `Δ(ρ)` of Eq. (25) is achieved, without enlarging `A` or `C`, by a Markov state
`⊕_{j<k} p_j µ^(j)_{A b^L_j} ⊗ µ^(j)_{b^R_j C}` on a decomposition
`B ↪ B̂ = ⊕_{j<k} b^L_j ⊗ b^R_j` with `k ≤ d_B²` and `dim b^L_j, dim b^R_j ≤ d_B`;
(ii) so the infimum is a minimum (a finite value);
(iii) `ρ ↦ Δ(ρ)` is continuous on the states of `ABC`. -/
theorem theorem_2 {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    (∃ (k : ℕ) (l r : Fin k → ℕ), k ≤ Fintype.card B ^ 2 ∧
      (∀ j, l j ≤ Fintype.card B ∧ r j ≤ Fintype.card B) ∧
      ∃ W : Matrix (BHat l r) B ℂ, IsIsometry W ∧
      ∃ (p : Fin k → ℝ) (μL : (j : Fin k) → Matrix (A × Fin (l j)) (A × Fin (l j)) ℂ)
        (μR : (j : Fin k) → Matrix (Fin (r j) × C) (Fin (r j) × C) ℂ),
        IsDist p ∧
        (∀ j, 0 < p j → QAlgorithms.IsDensityMatrix (μL j) ∧ QAlgorithms.IsDensityMatrix (μR j)) ∧
        IsMarkov (blockMarkov p μL μR) ∧
        relEnt (embed (1 : Matrix A A ℂ) W (1 : Matrix C C ℂ) ρ) (blockMarkov p μL μR) =
          Delta ρ) ∧
    Delta ρ ≠ ⊤ ∧
    ContinuousOn (fun σ : Matrix (A × B × C) (A × B × C) ℂ => Delta σ)
      {σ | QAlgorithms.IsDensityMatrix σ} := by sorry

end QMarkovRobust
