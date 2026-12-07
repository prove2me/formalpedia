-- Prove2me | Theorems.hex_8a.hex_08.Thm_QIPCPQMA_lemma_8_9
-- name    : QIPCPQMA.lemma_8_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:08.910761+00:00
-- url     : https://prove2.me/theorems/8a089f2e-47c6-505a-98db-cbeedb18c89a
-- title:
--   Lemma 8.9 — one extraction round nearly intertwines $Q_{i-1}$ and $Q_i$
-- statement:
--   There is a universal constant $K_0>0$ such that, in the setting of Section 3 with $r=M/m$ blocks, the following holds for every round $i\in[r]$. Let $U_i$ be the joint unitary of verifier and prover during round $i$ (acting only on $\mathsf P$, $\mathsf X_i$, $\mathsf W_i$), $|\varphi\rangle=\sum\alpha_{p,x,w}|p\rangle|x\rangle S|w\rangle$ the state before round $i$ and $|\varphi'\rangle=U_i|\varphi\rangle=\sum\alpha'_{p,x,w}|p\rangle|x\rangle S|w\rangle$ the state after it. With $r_j=w_j$ for $j\ge i$ and $r_j=x_j$ for $j<i$,
--
--   $$\big\|U_iQ_{i-1}(|0\rangle_{\mathsf T}|\varphi\rangle)-Q_iU_i(|0\rangle_{\mathsf T}|\varphi\rangle)\big\|^2\le K_0\Big(\sum_{\mathrm{dist}(r,C_W)\ge\eta_qd_{q,W}-m}|\alpha_{p,x,w}|^2+\sum_{\mathrm{dist}(r,C_W)\ge\eta_qd_{q,W}-m}|\alpha'_{p,x,w}|^2\Big).$$
--
--   A prover who manipulates only $m$ qubits at a time cannot change the decoded logical value without moving weight far from the code.
--
--   Differences from the source:
--   - generalization: C is the [DLV24] qLTC of Theorem 2.18 with the Fact 2.19 decoders (Notation 3.1) → any CodeSetup: a CSS code that is a qLTC with soundness ρ > 0, with logical bases F, G, generator matrices E_W, decoders D_W local with η_W and tester parameters ε, κ_W as listed in Notation 3.1; reason: the proof uses only these properties; the [DLV24] code with its decoders is a CodeSetup, so the statement specializes to the source
--   - encoding: Θ(1) (resp. Θ(·)) upper bound → ∃ K₀ > 0 chosen before all data (code, block size, state, prover, f); reason: the constant is universal; quantifying it first prevents an instance-dependent constant
--   - encoding: operators act on the register T of B_W qubits initialized to |0⟩ (Notation 3.4, eq. (3)) → T is kept implicit: on T = |0⟩ the operator is the diagonal phase (−1)^{f(K E_W D_W(·))} in the basis S_W|w⟩; reason: T starts in |0⟩ and is returned to |0⟩, so the action on the other registers and every norm are unchanged
--   - reading: U_i, the global unitary of the verifier's and prover's joint actions in round i → any unitary on P ⊗ X ⊗ W of the form V ⊗ I with V acting on P, X_i, W_i, written in the basis |p⟩|x⟩S_W|w⟩; reason: in round i the verifier only moves W_i and X_i and the prover acts on its register and the received block (Definitions 8.3, 8.5); S_W is a product of single-qubit gates
--   - encoding: dist(r, C_W) ≥ η_q d_{q,W} − m → ¬(dist(r, C_W) + m < η_q d_{q,W}) in [0, ∞]; reason: the same condition for finite d_{q,W}; it never holds when d_{q,W} = ∞
-- source:
--   Baocheng Sun, Thomas Vidick, Probabilistically Checking Quantum Proofs, with Interaction, arXiv:2606.09588v1, pp. 34-35, PDF 37-38, Lemma 8.9

import Definitions.hex_4c.hex_97.Def_QIPCPQMA_Extract

namespace QIPCPQMA

open Matrix

/-- arXiv:2606.09588v1, Lemma 8.9 (pp. 34–35, PDF 37–38). There is a universal constant
`K₀ > 0` (the `Θ(1)`) such that, in the setting of Section 3 with `r = M/m` blocks, for every
round `i ∈ [r]`, every joint round unitary `U_i` (acting on `P`, `X_i`, `W_i` only), every state
`φ` before round `i` and `φ' = U_i φ` after it, and every Boolean `f`,
`‖U_i Q_{i−1}(|0⟩_T φ) − Q_i U_i(|0⟩_T φ)‖² ≤ K₀ (∑_{dist(r,C_W) ≥ η_q d_{q,W} − m} |α_{p,x,w}|²
+ ∑_{dist(r,C_W) ≥ η_q d_{q,W} − m} |α'_{p,x,w}|²)`, with `r_j = w_j` for `j ≥ i` and
`r_j = x_j` for `j < i` (that is, `r = (x_1, …, x_{i−1}, w_i, …, w_r)`). -/
theorem lemma_8_9 :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ (C : CodeSetup) (W : PauliBasis) (P : Type) [Fintype P] [DecidableEq P]
      (m r : ℕ), 0 < m → C.M = r * m → ∀ (i : ℕ), 1 ≤ i → i ≤ r →
      ∀ (f : F2Vec C.B → ZMod 2) (U : Matrix (P × F2Vec C.M × F2Vec C.M)
        (P × F2Vec C.M × F2Vec C.M) ℂ), IsRoundUnitary m i U →
      ∀ α : P × F2Vec C.M × F2Vec C.M → ℂ, nsq α = 1 →
      nsq (U *ᵥ (extractQ C W P m (i - 1) f *ᵥ α) - extractQ C W P m i f *ᵥ (U *ᵥ α)) ≤
        K₀ * (farWeight C W m (partialMix m (i - 1)) α +
          farWeight C W m (partialMix m (i - 1)) (U *ᵥ α)) := by sorry

end QIPCPQMA
