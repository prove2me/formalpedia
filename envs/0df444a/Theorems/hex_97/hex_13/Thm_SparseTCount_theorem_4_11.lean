-- Prove2me | Theorems.hex_97.hex_13.Thm_SparseTCount_theorem_4_11
-- name    : SparseTCount.theorem_4_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:27.66459+00:00
-- url     : https://prove2.me/theorems/97139944-603c-5909-ae4e-2d22389efb42
-- title:
--   Theorem 4.11 — sparse Hamiltonian simulation with $O((s|t|+\log(1/\varepsilon))(\sqrt{2^ns(n+\log(s|t|/\varepsilon))}+\log(s|t|/\varepsilon)))$ T gates
-- statement:
--   There is an absolute constant $C$ such that for all $n$, $s\ge1$, every Hermitian row- and column-$s$-sparse $H\in\mathbb C^{2^n\times2^n}$ with $|H_{ij}|\le1$, every real $t$ with $|t|\ge1$ and every $0<\varepsilon<1$, there is a $(1,a,\varepsilon)$-block-encoding of $e^{-iHt}$ with $a\le C(n+\log_2(s|t|/\varepsilon))$, realized exactly by a unitary Clifford+T circuit with clean workspace using at most
--   $$C\,\big(s|t|+\log_2(1/\varepsilon)\big)\Big(\sqrt{2^ns\,(n+\log_2(s|t|/\varepsilon))}+\log_2(s|t|/\varepsilon)\Big)$$
--   $T$ gates.
--
--   Differences from the source:
--   - encoding: e^{−iHt} → NormedSpace.exp ((−i t) • H); reason: the matrix exponential
--   - encoding: an integer s with s̄ = 2^{⌈log s⌉} → s ≥ 1; reason: s̄ and log(s/ε) are undefined at s = 0; the case s = 0 is the zero matrix
--   - encoding: ‖A − α(⟨0^a| ⊗ I)U(|0^a⟩ ⊗ I)‖ ≤ ε → IsBlockEncoding U α ε A: U unitary on a + n qubits (ancillas first) and specNorm (A − α·block U) ≤ ε; reason: Definition 4.3 with the operator norm
--   - reading: O(·), Ω(·), Θ(·) and log → absolute constants quantified before every parameter; log is log₂ (Real.logb 2); reason: the paper's O/Ω are uniform absolute constants and its logarithms are base 2 (s̄ = 2^{⌈log s⌉}, log₂|C|)
--   - encoding: Clifford+T circuits: Clifford gates, T gates and clean ancillas in |0⟩ (Definition 2.1, p. 10) → circuits over the gate set {H, S, CNOT, T} (the published CliffordTS); unitary circuits are gate lists, adaptive circuits finite measurement trees (the published AdaptiveCircuit); reason: H, S, CNOT generate every Clifford unitary up to a global phase, which neither a channel nor a T count sees; T† = T S³ costs one T gate; measurement trees of finite depth are the paper's model (p. 10)
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, Theorem 4.11, p. 31

import Mathlib
import Definitions.hex_c5.hex_10.Def_SparseTCount_BlockEncoding

namespace SparseTCount

open QAlgorithms

/-- Theorem 4.11 (arXiv:2607.28260v2, p. 31). There is an absolute constant `C` such that for every
`s ≥ 1`, every Hermitian row- and column-`s`-sparse `2^n × 2^n` matrix `H` with `|H_ij| ≤ 1`, every
real `t` with `|t| ≥ 1` and every `0 < ε < 1` there is a `(1, a, ε)`-block-encoding of `e^{-iHt}`
with `a ≤ C (n + log₂(s|t|/ε))`, realized exactly by a unitary Clifford+T circuit with clean
workspace and T count at most
`C (s|t| + log₂(1/ε)) (√(2^n s (n + log₂(s|t|/ε))) + log₂(s|t|/ε))`. -/
theorem theorem_4_11 :
    ∃ C : ℝ, ∀ n s : ℕ, 1 ≤ s →
      ∀ H : Matrix (Qubits n) (Qubits n) ℂ, H.IsHermitian → IsRowColSparse H s →
        (∀ i j, ‖H i j‖ ≤ 1) → ∀ t : ℝ, 1 ≤ |t| → ∀ ε : ℝ, 0 < ε → ε < 1 →
          ∃ (a w : ℕ) (U : Matrix (Qubits (a + n)) (Qubits (a + n)) ℂ) (W : UCircuit (a + n + w)),
            IsBlockEncoding U 1 ε (NormedSpace.exp ((-(Complex.I * t)) • H)) ∧ RealizesU W U ∧
            (a : ℝ) ≤ C * (n + Real.logb 2 (s * |t| / ε)) ∧
            (tCount W : ℝ) ≤ C * (s * |t| + Real.logb 2 (1 / ε)) *
              (Real.sqrt ((2 : ℝ) ^ n * s * (n + Real.logb 2 (s * |t| / ε))) +
                Real.logb 2 (s * |t| / ε)) := by sorry

end SparseTCount
