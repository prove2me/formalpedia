-- Prove2me | Theorems.hex_b0.hex_28.Thm_QMA2QuantumSep_lemma_6_1
-- name    : QMA2QuantumSep.lemma_6_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:01:27.601855+00:00
-- url     : https://prove2.me/theorems/b0286d92-221a-5468-9bce-498f73da8318
-- title:
--   Lemma 6.1: a disentangler turns a QMA(2) verifier for $\mathsf{AES}_D$ into a QMA verifier with completeness $c-\delta$ and soundness $s+\varepsilon$
-- statement:
--   Assume a QMA(2) verifier takes a pair of witnesses of dimension $D'$, makes $t$ queries to the oracle and decides $\mathsf{AES}_D$ with completeness $c$ and soundness $s$ (on product witnesses). If there is an $(\varepsilon,\delta)$-disentangler $\Lambda$ with output dimension $D'$ and $m$ input qubits, then there is a QMA verifier for $\mathsf{AES}_D$ making $t$ queries, taking an $m$-qubit witness, with completeness $c-\delta$ and soundness $s+\varepsilon$. This holds for all $D,D',m,t$ and all real $c,s,\varepsilon,\delta$.
--
--   Differences from the source:
--   - encoding: QMA / QMA(2) verifier in the query model (footnote 4: efficiency ignored, only queries to U_P count) → QVerifier: witness register ⊗ workspace (oracle register ℂ²⊗ℂ^D⊗ℂ^D and ℂ^{W+1}, any W) started in a fixed basis state, unitaries V_0..V_q interleaved with q applications of U_P on the oracle register, projective accepting measurement; reason: querying another register is a swap inside the adjacent V_i; a fixed basis state is |0⟩ up to relabelling; a two-outcome POVM becomes projective after enlarging W (Naimark)
--   - encoding: witness states ρ (QMA) and product witnesses σ₁ ⊗ σ₂ (QMA(2)) → density matrices ρ (WildeQIT.IsDensityOperator) and Kronecker products ρ₁ ⊗ ρ₂ of density matrices; reason: the paper's witnesses are quantum states; mixed states are allowed, as in [Wat09]
--   - encoding: Λ : B(ℂ^{2^m}) → B(ℂ^D ⊗ ℂ^D) a quantum channel; trace distance ½‖·‖₁; separable states → Λ : MatrixMap (Fin m → Bool) (Fin D × Fin D) ℂ, completely positive (published IsCompletelyPositive: Λ ⊗ id_n positive for all n) and trace preserving; traceDist = ½·WildeQIT.traceNorm; IsSeparable = convex hull of ρ_A ⊗ ρ_B; reason: same objects (Definition 2.1, §3); m input qubits index ℂ^{2^m} by bit strings
--   - reading: Y_D defined from one fixed rank-one product projector ψ ⊗ ϕ (Definition 5.2) → the statement holds for every choice of unit vectors ψ, ϕ (yesAES ψ ϕ); reason: Y_D = {(U⊗V)(ψ⊗ϕ)(U⊗V)†} is the same set for every choice, since all rank-one product projectors are locally unitarily equivalent
-- source:
--   Bostanci et al., arXiv:2609.02865v1, Lemma 6.1, p. 17

import Mathlib
import Definitions.hex_cf.hex_9b.Def_QMA2QuantumSep_QueryModel
import Definitions.hex_48.hex_b0.Def_QMA2QuantumSep_Disentangler

set_option autoImplicit false

namespace QMA2QuantumSep

/-- Lemma 6.1 (arXiv:2609.02865v1, p. 17). Assume there is a QMA(2) verifier taking a pair of
witnesses of dimension `D′`, with completeness `c` and soundness `s`, for the `AES_D` problem, making
`t` queries to the oracle. If there is an `(ε, δ)`-disentangler `Λ` with output dimension `D′` and
`m` input qubits, then there is a QMA algorithm for `AES_D` making `t` queries, taking an `m`-qubit
witness, with completeness `c − δ` and soundness `s + ε`. -/
theorem lemma_6_1 {D D' m t : ℕ} (c s ε δ : ℝ) (ψ ϕ : Fin D → ℂ)
    (hψ : IsUnitVec ψ) (hϕ : IsUnitVec ϕ)
    (A₂ : QMA2QueryVerifier D D' D' t) (hA₂ : DecidesAES2 A₂ ψ ϕ c s)
    (Λ : MatrixMap (Fin m → Bool) (Fin D' × Fin D') ℂ) (hΛ : IsDisentangler Λ ε δ) :
    ∃ A : QMAQueryVerifier D m t, DecidesAES A ψ ϕ (c - δ) (s + ε) := by sorry

end QMA2QuantumSep
