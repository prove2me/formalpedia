-- Prove2me | Theorems.hex_4d.hex_e8.Thm_SparseTCount_corollary_2_4
-- name    : SparseTCount.corollary_2_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:35.463857+00:00
-- url     : https://prove2.me/theorems/4de89804-1ace-5bbf-bb26-309ae2ed3401
-- title:
--   Corollary 2.4 — adaptive preparation with expected T count $\le t$ gives an $(n+2t)$-qubit Pauli-postselection normal form
-- statement:
--   Let $\mathcal A$ be an adaptive Clifford+T circuit on $n+a$ qubits that prepares the $n$-qubit state $|\phi\rangle$ from $|0^n\rangle|0^a\rangle$ within trace-distance error $\varepsilon$, i.e. $\tfrac12\|\mathcal A(|0^{n+a}\rangle\langle0^{n+a}|)-|\phi\rangle\langle\phi|\otimes|0^a\rangle\langle0^a|\|_1\le\varepsilon$, and whose expected T count is at most the integer $t$. Then there are an $n$-qubit state $|\psi\rangle$, an $(n+2t)$-qubit Clifford unitary $C$ and Hermitian Paulis $P_1,\dots,P_{2t}$ on $n+2t$ qubits such that
--   $$|\psi\rangle|0^{2t}\rangle\ \propto\ C(I+P_{2t})\cdots(I+P_1)\big(|0^n\rangle|T\rangle^{\otimes2t}\big)\qquad\text{and}\qquad\tfrac12\big\||\psi\rangle\langle\psi|-|\phi\rangle\langle\phi|\big\|_1\le\sqrt{6\varepsilon}.$$
--
--   Since the normal form has size independent of the circuit, counting normal forms bounds the number of states preparable with few $T$ gates; every lower bound of the paper uses this.
--
--   Differences from the source:
--   - reading: 'has expected T count at most t' with 2t magic states → t : ℕ and T_{|0⟩⟨0|}(𝒜) ≤ t; reason: the paper's convention on p. 11: 't is an integer upper bound on the expected T count'
--   - encoding: |ψ⟩|0^{2t}⟩ ∝ C(I + P_{2t})⋯(I + P_1)(|0^n⟩|T⟩^{⊗2t}) → ∃ c ∈ ℂ, c ≠ 0, with c·(|ψ⟩ ⊗ |0^{2t}⟩) = C (I + P_{2t})⋯(I + P_1)(|0^n⟩|T⟩^{⊗2t}); reason: '∝ denotes equality up to a nonzero scalar' (p. 11)
--   - encoding: Clifford unitary; Hermitian Pauli → a unitary C with C P C† in the Pauli group for every Pauli P; ± a Pauli string; reason: the standard definitions; global phases are included in the Clifford group
--   - encoding: Clifford+T circuits: Clifford gates, T gates and clean ancillas in |0⟩ (Definition 2.1, p. 10) → circuits over the gate set {H, S, CNOT, T} (the published CliffordTS); unitary circuits are gate lists, adaptive circuits finite measurement trees (the published AdaptiveCircuit); reason: H, S, CNOT generate every Clifford unitary up to a global phase, which neither a channel nor a T count sees; T† = T S³ costs one T gate; measurement trees of finite depth are the paper's model (p. 10)
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, Corollary 2.4, p. 11

import Mathlib
import Definitions.hex_f6.hex_b3.Def_SparseTCount_Circuits
import Definitions.hex_27.hex_e8.Def_SparseTCount_Stabilizer

namespace SparseTCount

open QAlgorithms

/-- Corollary 2.4 (arXiv:2607.28260v2, p. 11). Let `𝒜` be an adaptive Clifford+T circuit on
`n + a` wires that prepares the `n`-qubit state `|φ⟩` within trace-distance error `ε` from
`|0^n⟩|0^a⟩` and has expected T count at most the integer `t`. Then there are a state `|ψ⟩`, an
`(n + 2t)`-qubit Clifford unitary `C`, Hermitian Paulis `P_1, …, P_{2t}` on `n + 2t` qubits and a
nonzero scalar `c` with `c |ψ⟩|0^{2t}⟩ = C (I + P_{2t}) ⋯ (I + P_1) (|0^n⟩|T⟩^{⊗2t})` and
`½ ‖|ψ⟩⟨ψ| − |φ⟩⟨φ|‖₁ ≤ √(6ε)`. -/
theorem corollary_2_4 {n a : ℕ} (A : ACircuit (n + a)) (φ : Qubits n → ℂ) (hφ : IsUnitVec φ)
    (ε : ℝ) (t : ℕ) (hprep : PrepWithin (A.apply (zeroDM (n + a))) φ ε)
    (hT : A.expT (zeroDM (n + a)) ≤ t) :
    ∃ (ψ : Qubits n → ℂ) (C : Matrix (Qubits (n + 2 * t)) (Qubits (n + 2 * t)) ℂ)
      (P : Fin (2 * t) → Matrix (Qubits (n + 2 * t)) (Qubits (n + 2 * t)) ℂ) (c : ℂ),
      IsUnitVec ψ ∧ IsClifford C ∧ (∀ i, IsHermPauli (P i)) ∧ c ≠ 0 ∧
      (fun y => c * padZero (2 * t) ψ y) = (C * postselProd P).mulVec (normalFormInput n (2 * t)) ∧
      WildeQIT.traceNorm (pureDM ψ - pureDM φ) / 2 ≤ Real.sqrt (6 * ε) := by sorry

end SparseTCount
