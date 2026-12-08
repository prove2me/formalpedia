-- Prove2me | Theorems.hex_9e.hex_14.Thm_QMarkovRobust_example_8
-- name    : QMarkovRobust.example_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:46.983991+00:00
-- url     : https://prove2.me/theorems/9e14dbab-7051-54fd-a889-d06f38097c60
-- title:
--   Example 8 — for cq-ensembles $\min_\tau D(\rho\|\omega[\delta,\tau])=H(A|K)+H(K|A)$ per POVM, so $\Delta(\rho)=\inf_{\text{POVM}}\,[H(A|K)+H(K|A)]$
-- statement:
--   Let $p$ be a probability vector on a finite set $J$, and let $\psi_j$ be unit vectors of $B$. Put $\rho_{ABC}=\sum_jp_j|j\rangle\langle j|_A\otimes|\psi_j\rangle\langle\psi_j|_B\otimes|j\rangle\langle j|_C$ with orthonormal $|j\rangle$ on $A$ and $C$ (Eq. (77)).
--
--   (a) (Eq. (80)) For every direct sum decomposition $\delta: B\hookrightarrow\hat B=\bigoplus_{k<m}B_k$ (an isometry $V$), inducing the POVM $M_k=V^\dagger P_kV$ on $B$ with outcome register $K$, every family of tensor embeddings $\tau_k:B_k\hookrightarrow b^L_k\otimes b^R_k$ gives $D(\rho\|\omega[\delta,\tau])\ge H(A|K)+H(K|A)$, and some family attains equality, where the entropies are those of the classical joint law $P(j,k)=p_j\langle\psi_j|M_k|\psi_j\rangle$.
--
--   (b) Hence
--   $$\Delta(\rho)=\inf_{(M_k)}\big[H(A|K)+H(K|A)\big]_P,$$
--   the infimum over all finite POVMs $(M_k)_{k<m}$ on $B$ (bits).
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces A, B, C (p. 4) → finite index types A, B, C : Type; operators on A ⊗ B ⊗ C are complex matrices indexed by A × (B × C); reason: every finite-dimensional space is ℂ^n for a finite index set; register order A, B, C fixed for the mission
--   - encoding: S(ρ) = −Tr ρ log ρ with log the binary logarithm (p. 1) → vnEntropy ρ = −Re Tr(ρ · cfc (Real.logb 2) ρ); Real.logb 2 0 = 0 gives 0 log 0 = 0; reason: the trace is real on Hermitian operators; same value on every state
--   - encoding: infimum over Markov states µ on all finite-dimensional extensions Â ⊇ A, B̂ ⊇ B, Ĉ ⊇ C, ρ carried along the embeddings (Eq. (25), p. 5) → Delta ρ = ⨅ over a b c : ℕ, isometries V_A : A → ℂ^a, V_B : B → ℂ^b, V_C : C → ℂ^c and Markov µ on Fin a × Fin b × Fin c of relEnt ((V_A ⊗ V_B ⊗ V_C) ρ (V_A ⊗ V_B ⊗ V_C)†) µ, in EReal; reason: every finite-dimensional extension with its isometric embedding is unitarily equivalent to some ℂ^n with an isometry, and D is unitarily invariant; dimensions are unbounded as in the paper
--   - reading: Eq. (80): for a POVM (M_k), using B̂ = K b^L b^R, D(ρ‖ω[δ,τ]) = S(A|K) + S(K|A) after choosing b^L b^R optimally → clause (a): for every isometry V : B → ⊕_k ℂ^{b_k} (the decomposition δ, inducing M_k = V† P_k V), every family of isometries τ_k gives relEnt ≥ H(A|K) + H(K|A) and some family attains it; reason: the paper's POVM enters ω[δ,τ] through a decomposition of B̂ ((37)-(41)), and by Naimark every finite POVM is V† P_k V for some isometry V, so quantifying over V covers every POVM
--   - reading: (no displayed formula) the consequence of (80) for Δ → clause (b): Delta (ex8State p ψ) = ⨅ over m and POVMs M : Fin m → PSD matrices with Σ M k = 1 of H(A|K) + H(K|A) for the law P(j,k) = p_j Re⟨ψ_j|M_k|ψ_j⟩; reason: every decomposition of B̂ induces a POVM M_j = P P_j P on B (proof of Theorem 2, (37)-(41)); this states the example's content for Δ in addition to (80)
--   - encoding: 'the states of A and C are meant to be mutually orthogonal states' → A = C = ℂ^J with the standard basis |j⟩; reason: any orthonormal family is the standard basis after a local unitary, which leaves Δ unchanged
--   - encoding: S(A|K), S(K|A) of the classical registers A, K of ω → classical conditional entropies H(A|K) = H(AK) − H(K), H(K|A) = H(AK) − H(A) of P; reason: the paper notes A and K are classical registers (p. 13)
-- source:
--   B. Ibinson, N. Linden, A. Winter, Robustness of quantum Markov chains, arXiv:quant-ph/0611057v1, Example 8, p. 12

import Mathlib
import Definitions.hex_2d.hex_9e.Def_QMarkovRobust_Delta
import Definitions.hex_46.hex_d8.Def_QMarkovRobust_Blocks
import Definitions.hex_e2.hex_8e.Def_QMarkovRobust_Examples

open scoped ComplexOrder

namespace QMarkovRobust

/-- Ibinson, Linden, Winter, arXiv:quant-ph/0611057v1, Example 8 (PDF pp. 12-13), Eqs. (77)-(80).
For a probability vector `p` on a finite set `J` and unit vectors `ψ_j` of `B`, let
`ρ_ABC = Σ_j p_j |j⟩⟨j|_A ⊗ |ψ_j⟩⟨ψ_j|_B ⊗ |j⟩⟨j|_C` (`A = C = ℂ^J`).
(a) Eq. (80): for every direct sum decomposition `δ : B ↪ B̂ = ⊕_{k<m} B_k` (an isometry `V`),
inducing the POVM `M_k = V† P_k V` on `B` with outcome register `K`, every choice of tensor
embeddings `τ_k : B_k ↪ b^L_k ⊗ b^R_k` gives `D(ρ‖ω[δ,τ]) ≥ H(A|K) + H(K|A)`, and some choice
attains it, for the classical joint law `P(j, k) = p_j ⟨ψ_j|M_k|ψ_j⟩` of `A` and `K`;
(b) hence `Δ(ρ) = inf_{POVMs (M_k)} [H(A|K) + H(K|A)]` over all finite POVMs on `B` (bits). -/
theorem example_8 {J B : Type} [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]
    (p : J → ℝ) (hp : IsDist p) (ψ : J → B → ℂ) (hψ : ∀ j, IsUnitVec (ψ j)) :
    (∀ {m : ℕ} (b : Fin m → ℕ) (V : Matrix (Σ k : Fin m, Fin (b k)) B ℂ), IsIsometry V →
      (∀ (l r : Fin m → ℕ) (τ : (k : Fin m) → Matrix (Fin (l k) × Fin (r k)) (Fin (b k)) ℂ),
        (∀ k, IsIsometry (τ k)) →
        ((condEntFst (povmLaw p ψ (inducedPOVM V)) + condEntSnd (povmLaw p ψ (inducedPOVM V))
            : ℝ) : EReal) ≤
          relEnt (embed (1 : Matrix J J ℂ) (Matrix.blockDiagonal' τ * V) (1 : Matrix J J ℂ)
              (ex8State p ψ))
            (omegaDT (embed (1 : Matrix J J ℂ) (Matrix.blockDiagonal' τ * V) (1 : Matrix J J ℂ)
              (ex8State p ψ)))) ∧
      ∃ (l r : Fin m → ℕ) (τ : (k : Fin m) → Matrix (Fin (l k) × Fin (r k)) (Fin (b k)) ℂ),
        (∀ k, IsIsometry (τ k)) ∧
        relEnt (embed (1 : Matrix J J ℂ) (Matrix.blockDiagonal' τ * V) (1 : Matrix J J ℂ)
            (ex8State p ψ))
          (omegaDT (embed (1 : Matrix J J ℂ) (Matrix.blockDiagonal' τ * V) (1 : Matrix J J ℂ)
            (ex8State p ψ))) =
          ((condEntFst (povmLaw p ψ (inducedPOVM V)) + condEntSnd (povmLaw p ψ (inducedPOVM V))
            : ℝ) : EReal)) ∧
    Delta (ex8State p ψ) =
      ⨅ (m : ℕ) (M : Fin m → Matrix B B ℂ) (_ : (∀ k, (M k).PosSemidef) ∧ ∑ k, M k = 1),
        ((condEntFst (povmLaw p ψ M) + condEntSnd (povmLaw p ψ M) : ℝ) : EReal) := by sorry

end QMarkovRobust
