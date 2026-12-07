-- Prove2me | Theorems.hex_6d.hex_c0.Thm_SparseTCount_theorem_4_7
-- name    : SparseTCount.theorem_4_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:11.851001+00:00
-- url     : https://prove2.me/theorems/6dc0467e-fc46-51cd-bdee-430d9a71c22c
-- title:
--   Theorem 4.7 — the controlled complex sparse block encoding has the same T count
-- statement:
--   There is an absolute constant $C$ such that for all $n$, $s\ge1$, $0<\varepsilon_{\mathrm{BE}}\le1/2$ and every complex row- and column-$s$-sparse $A\in\mathbb C^{2^n\times2^n}$ with $|a_{ij}|\le1$ there is a block encoding $U$ of $A$ with the guarantees of Lemma 4.6 — a $(2\bar s,a,\varepsilon_{\mathrm{BE}})$-block-encoding with $a\le C(n+\log_2(s/\varepsilon_{\mathrm{BE}}))$, realized exactly by a Clifford+T circuit with T count and qubit count at most $C\big(\sqrt{2^ns(n+\log_2(1/\varepsilon_{\mathrm{BE}}))}+\log_2(1/\varepsilon_{\mathrm{BE}})\big)$ — whose controlled version
--   $$|0\rangle\langle0|\otimes I+|1\rangle\langle1|\otimes U$$
--   is realized exactly by a unitary Clifford+T circuit with clean workspace using at most $C\big(\sqrt{2^ns(n+\log_2(1/\varepsilon_{\mathrm{BE}}))}+\log_2(1/\varepsilon_{\mathrm{BE}})\big)$ $T$ gates.
--
--   Differences from the source:
--   - reading: 'the controlled version of the block encoding in Lemma 4.6' → a block encoding U that satisfies every guarantee of Lemma 4.6 (parameters, ancilla bound, T and qubit count of an exact realization) and whose controlled version has the stated T count; reason: Lemma 4.6 is an existence statement; 'the block encoding in Lemma 4.6' is one with its guarantees
--   - encoding: |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U → the published controlledQubits U (control on wire 0); reason: notation only
--   - encoding: an integer s with s̄ = 2^{⌈log s⌉} → s ≥ 1; reason: s̄ and log(s/ε) are undefined at s = 0; the case s = 0 is the zero matrix
--   - encoding: ‖A − α(⟨0^a| ⊗ I)U(|0^a⟩ ⊗ I)‖ ≤ ε → IsBlockEncoding U α ε A: U unitary on a + n qubits (ancillas first) and specNorm (A − α·block U) ≤ ε; reason: Definition 4.3 with the operator norm
--   - reading: O(·), Ω(·), Θ(·) and log → absolute constants quantified before every parameter; log is log₂ (Real.logb 2); reason: the paper's O/Ω are uniform absolute constants and its logarithms are base 2 (s̄ = 2^{⌈log s⌉}, log₂|C|)
--   - encoding: Clifford+T circuits: Clifford gates, T gates and clean ancillas in |0⟩ (Definition 2.1, p. 10) → circuits over the gate set {H, S, CNOT, T} (the published CliffordTS); unitary circuits are gate lists, adaptive circuits finite measurement trees (the published AdaptiveCircuit); reason: H, S, CNOT generate every Clifford unitary up to a global phase, which neither a channel nor a T count sees; T† = T S³ costs one T gate; measurement trees of finite depth are the paper's model (p. 10)
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, Theorem 4.7, p. 30

import Mathlib
import Definitions.hex_c5.hex_10.Def_SparseTCount_BlockEncoding

namespace SparseTCount

open QAlgorithms

/-- Theorem 4.7 (arXiv:2607.28260v2, p. 30). There is an absolute constant `C` such that for every
`s ≥ 1`, every `0 < ε ≤ 1/2` and every complex row- and column-`s`-sparse `2^n × 2^n` matrix `A`
with `|a_ij| ≤ 1` there is a block encoding `U` of `A` with the guarantees of Lemma 4.6 (a
`(2 s̄, a, ε)`-block-encoding, `a ≤ C (n + log₂(s/ε))`, realized exactly by a Clifford+T circuit with
T count and qubit count at most `C (√(2^n s (n + log₂(1/ε))) + log₂(1/ε))`) whose controlled version
`|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U` is realized exactly by a unitary Clifford+T circuit with clean workspace
and T count at most `C (√(2^n s (n + log₂(1/ε))) + log₂(1/ε))`. -/
theorem theorem_4_7 :
    ∃ C : ℝ, ∀ n s : ℕ, 1 ≤ s → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∀ A : Matrix (Qubits n) (Qubits n) ℂ, IsRowColSparse A s → (∀ i j, ‖A i j‖ ≤ 1) →
        ∃ (a : ℕ) (U : Matrix (Qubits (a + n)) (Qubits (a + n)) ℂ),
          IsBlockEncoding U (2 * sBar s) ε A ∧ (a : ℝ) ≤ C * (n + Real.logb 2 (s / ε)) ∧
          (∃ (w : ℕ) (W : UCircuit (a + n + w)), RealizesU W U ∧
            (tCount W : ℝ) ≤ C * (Real.sqrt ((2 : ℝ) ^ n * s * (n + Real.logb 2 (1 / ε))) +
              Real.logb 2 (1 / ε)) ∧
            ((a + n + w : ℕ) : ℝ) ≤ C * (Real.sqrt ((2 : ℝ) ^ n * s * (n + Real.logb 2 (1 / ε))) +
              Real.logb 2 (1 / ε))) ∧
          (∃ (w : ℕ) (W : UCircuit (a + n + 1 + w)), RealizesU W (controlledQubits U) ∧
            (tCount W : ℝ) ≤ C * (Real.sqrt ((2 : ℝ) ^ n * s * (n + Real.logb 2 (1 / ε))) +
              Real.logb 2 (1 / ε))) := by sorry

end SparseTCount
