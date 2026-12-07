-- Prove2me | Theorems.hex_b5.hex_0c.Thm_SparseTCount_theorem_4_12
-- name    : SparseTCount.theorem_4_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:57.354896+00:00
-- url     : https://prove2.me/theorems/b50c2b46-0b35-5eab-8789-cb5824e82b2e
-- title:
--   Theorem 4.12 — sparse quantum linear-system solving with $O(s\kappa\log(1/\varepsilon)(\sqrt{2^ns(n+\log(s\kappa/\varepsilon))}+\log(s\kappa/\varepsilon)))$ T gates
-- statement:
--   There is an absolute constant $C$ such that for every invertible row- and column-$s$-sparse $A\in\mathbb C^{2^n\times2^n}$ with $\|A\|\le1$ and $\|A^{-1}\|=\kappa$, every $n$-qubit state $|b\rangle$ and every $0<\varepsilon<1$, an adaptive Clifford+T circuit with clean ancillas prepares the normalized solution $A^{-1}|b\rangle/\|A^{-1}|b\rangle\|$ from $|0^n\rangle$ within trace-distance error $\varepsilon$ with expected T count at most
--   $$C\,s\kappa\log_2(1/\varepsilon)\Big(\sqrt{2^ns\,(n+\log_2(s\kappa/\varepsilon))}+\log_2(s\kappa/\varepsilon)\Big).$$
--
--   Differences from the source:
--   - reading: 'can be prepared to error ε with T count O(…)' → an adaptive Clifford+T circuit preparing x/‖x‖ within trace-distance error ε (clean ancillas), with expected T count ≤ C(…); reason: trace distance is the paper's preparation error (p. 10; the proof's Euclidean bound on normalized vectors implies it); the cited solver [15] may use measurements, so the circuit may be adaptive and its cost is the expected T count (Table 1 caption allows non-unitary circuits only where stated; this is the declared reading of the planning brief)
--   - encoding: invertible A, κ = ‖A^{−1}‖ → IsUnit A, κ = specNorm A⁻¹; reason: notation only
--   - encoding: 'prepared up to trace-distance error ε' (p. 10) → on n + a wires from |0^{n+a}⟩: ½‖output − |ψ⟩⟨ψ| ⊗ |0^a⟩⟨0^a|‖₁ ≤ ε (PrepWithin); reason: the paper's preparation convention; the ancillas must come back clean
--   - reading: O(·), Ω(·), Θ(·) and log → absolute constants quantified before every parameter; log is log₂ (Real.logb 2); reason: the paper's O/Ω are uniform absolute constants and its logarithms are base 2 (s̄ = 2^{⌈log s⌉}, log₂|C|)
--   - encoding: Clifford+T circuits: Clifford gates, T gates and clean ancillas in |0⟩ (Definition 2.1, p. 10) → circuits over the gate set {H, S, CNOT, T} (the published CliffordTS); unitary circuits are gate lists, adaptive circuits finite measurement trees (the published AdaptiveCircuit); reason: H, S, CNOT generate every Clifford unitary up to a global phase, which neither a channel nor a T count sees; T† = T S³ costs one T gate; measurement trees of finite depth are the paper's model (p. 10)
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, Theorem 4.12, p. 32

import Mathlib
import Definitions.hex_f6.hex_b3.Def_SparseTCount_Circuits
import Definitions.hex_c5.hex_10.Def_SparseTCount_BlockEncoding

namespace SparseTCount

open QAlgorithms

/-- Theorem 4.12 (arXiv:2607.28260v2, p. 32). There is an absolute constant `C` such that for every
invertible row- and column-`s`-sparse `2^n × 2^n` matrix `A` with `‖A‖ ≤ 1` and `‖A^{-1}‖ = κ`,
every `n`-qubit unit vector `|b⟩` and every `0 < ε < 1`, an adaptive Clifford+T circuit with clean
ancillas prepares the normalized solution `A^{-1}|b⟩ / ‖A^{-1}|b⟩‖` from `|0^n⟩` within
trace-distance error `ε` with expected T count at most
`C s κ log₂(1/ε) (√(2^n s (n + log₂(sκ/ε))) + log₂(sκ/ε))`. -/
theorem theorem_4_12 :
    ∃ C : ℝ, ∀ n s : ℕ, ∀ A : Matrix (Qubits n) (Qubits n) ℂ, IsUnit A → IsRowColSparse A s →
      specNorm A ≤ 1 → ∀ b : Qubits n → ℂ, IsUnitVec b → ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ (a : ℕ) (𝒜 : ACircuit (n + a)),
          PrepWithin (𝒜.apply (zeroDM (n + a))) (normalize (A⁻¹.mulVec b)) ε ∧
          𝒜.expT (zeroDM (n + a)) ≤ C * s * specNorm A⁻¹ * Real.logb 2 (1 / ε) *
            (Real.sqrt ((2 : ℝ) ^ n * s * (n + Real.logb 2 (s * specNorm A⁻¹ / ε))) +
              Real.logb 2 (s * specNorm A⁻¹ / ε)) := by sorry

end SparseTCount
