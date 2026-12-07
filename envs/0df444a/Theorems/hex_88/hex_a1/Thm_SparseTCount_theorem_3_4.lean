-- Prove2me | Theorems.hex_88.hex_a1.Thm_SparseTCount_theorem_3_4
-- name    : SparseTCount.theorem_3_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:45.151094+00:00
-- url     : https://prove2.me/theorems/88a106ca-81f3-5948-b8af-90c219dabba2
-- title:
--   Theorem 3.4 — approximate sparse QROM with $O_\varepsilon(\min\{s,\sqrt{sm}\})$ T gates on every random branch
-- statement:
--   For every fixed $0<\varepsilon<1/128$ there is a constant $C_\varepsilon$ such that for every set $S\subseteq\{0,1\}^n$ of size $s\ge2$ and every data vector $d$ with support $S$ and message length $m$ there is an adaptive Clifford+T circuit $\mathcal A$ on $n+m+a$ qubits with
--
--   1. $\|\mathcal E|_{\mathcal H}-\Phi_d\|_\diamond\le\varepsilon$ on $\mathcal H=\operatorname{span}\{|x\rangle|0^m\rangle|0^a\rangle\}$ (all addresses);
--   2. at most $C_\varepsilon\min\{s,\sqrt{sm}\}$ $T$ gates on every branch, i.e. for every choice of the classical randomness;
--   3. $a\le C_\varepsilon\big(m+\log_2 s+\min\{s,\sqrt{sm}\}\big)$ ancillas.
--
--   Allowing a constant channel error removes the $\Theta(n)$ term of the exact bound (Theorem 3.2); Corollary 5.4 shows the result is optimal.
--
--   Differences from the source:
--   - reading: 'for every fixed 0 < ε < 1/128 … O(min{s, √(sm)})' → ∀ ε ∈ (0, 1/128), ∃ C_ε, ∀ n, m, S, d; reason: the theorem fixes ε first; the proof's k = ⌈2 log(4/ε)⌉ enters the constant
--   - reading: 'an adaptive Clifford+T circuit with O(min) T gates for every choice of the classical randomness'; error of the channel averaged over the randomness → one adaptive circuit whose worst-case T count over all branches (maxT) is ≤ C_ε min{s, √(sm)}, with the randomness drawn inside the circuit, and whose channel satisfies the diamond bound; reason: the proof draws the random bits 'one at a time by Hadamard gates and measurements' (p. 22); the circuit's channel is the average over the randomness
--   - encoding: ‖E_d|_H − Φ_d‖_⋄ ≤ ε with ‖M‖_⋄ = sup_{k≥1} sup_{X≠0} ‖(M ⊗ I_k)(X)‖₁/‖X‖₁ (pp. 9, 12–13) → for every k ≥ 1 and every X supported on ℂ^k ⊗ H: ‖(id_k ⊗ E)(X) − (id_k ⊗ Φ)(X)‖₁ ≤ ε ‖X‖₁, Φ(X) = V X V† with V the partial isometry |x⟩|0^m⟩|0^a⟩ ↦ |x⟩|d_x⟩|0^a⟩; reason: the universal form of 'sup ≤ ε'; on operators supported on H, O_d X O_d† = V X V† for every unitary extension O_d; the reference system is written first, which does not change trace norms
--   - reading: O(·), Ω(·), Θ(·) and log → absolute constants quantified before every parameter; log is log₂ (Real.logb 2); reason: the paper's O/Ω are uniform absolute constants and its logarithms are base 2 (s̄ = 2^{⌈log s⌉}, log₂|C|)
--   - encoding: Clifford+T circuits: Clifford gates, T gates and clean ancillas in |0⟩ (Definition 2.1, p. 10) → circuits over the gate set {H, S, CNOT, T} (the published CliffordTS); unitary circuits are gate lists, adaptive circuits finite measurement trees (the published AdaptiveCircuit); reason: H, S, CNOT generate every Clifford unitary up to a global phase, which neither a channel nor a T count sees; T† = T S³ costs one T gate; measurement trees of finite depth are the paper's model (p. 10)
--   - encoding: addresses x ∈ {0,1}^n, data d_x ∈ {0,1}^m, registers |x⟩|z⟩|0^a⟩ → Qubits n = Fin n → Bool; the basis state reg3 x z w = Fin.append (Fin.append x z) w on n + m + a wires; reason: notation only
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, Theorem 3.4, p. 21

import Mathlib
import Definitions.hex_c9.hex_a2.Def_SparseTCount_QROM

namespace SparseTCount

open QAlgorithms

/-- Theorem 3.4 (arXiv:2607.28260v2, p. 21). For every fixed `0 < ε < 1/128` there is a constant
`C_ε` such that for every set `S ⊆ {0,1}^n` of size `s ≥ 2` and every data vector `d` with support
`S` and message length `m`, there is an adaptive Clifford+T circuit (its classical randomness drawn
by Hadamard gates and measurements) implementing the sparse QROM `O_d` with diamond-norm error at
most `ε` on `H = span{|x⟩|0^m⟩|0^a⟩}`, using at most `C_ε min{s, √(sm)}` T gates on every branch and
`a ≤ C_ε (m + log₂ s + min{s, √(sm)})` ancillas. -/
theorem theorem_3_4 :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 128 → ∃ C : ℝ,
      ∀ (n m : ℕ) (S : Finset (Qubits n)) (d : DataVec n m), supp d = S → 2 ≤ S.card →
        ∃ (a : ℕ) (A : ACircuit (n + m + a)), IsAdaptiveQROM A d Set.univ ε ∧
          (A.maxT : ℝ) ≤ C * min (S.card : ℝ) (Real.sqrt (S.card * m)) ∧
          (a : ℝ) ≤ C * (m + Real.logb 2 S.card + min (S.card : ℝ) (Real.sqrt (S.card * m))) := by sorry

end SparseTCount
