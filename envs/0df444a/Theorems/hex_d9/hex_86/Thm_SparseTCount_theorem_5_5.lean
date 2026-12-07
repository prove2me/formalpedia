-- Prove2me | Theorems.hex_d9.hex_86.Thm_SparseTCount_theorem_5_5
-- name    : SparseTCount.theorem_5_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:38.234936+00:00
-- url     : https://prove2.me/theorems/d9861d1b-a254-5f4e-9dec-3d99343f8e55
-- title:
--   Theorem 5.5 — sparse state preparation needs $\Omega(\min\{s,\sqrt{s\log(2^{n+1}/s)}\}+\sqrt{s\log(1/\varepsilon)}+\log(1/\varepsilon))$ expected T gates
-- statement:
--   There is an absolute constant $c>0$ such that for all $n\ge2$, $4\le s\le2^n$ and $0<\varepsilon\le1/64$ there is an $n$-qubit state $|\psi\rangle$ with at most $s$ nonzero amplitudes such that every adaptive Clifford+T circuit $\mathcal A$ (any number of ancillas and measurements) preparing $|\psi\rangle$ from $|0^n\rangle|0^a\rangle$ within trace-distance error $\varepsilon$ has expected T count
--   $$T(\mathcal A)\ \ge\ c\Big(\min\Big\{s,\sqrt{s\log_2(2^{n+1}/s)}\Big\}+\sqrt{s\log_2(1/\varepsilon)}+\log_2(1/\varepsilon)\Big).$$
--
--   With Theorem 4.2 this determines the T count of sparse state preparation.
--
--   Differences from the source:
--   - reading: 'there exists an s-sparse state |ψ⟩ such that any adaptive circuit … has expected T count at least Ω(…)' → ∃ c > 0 absolute before n, s, ε; for each n, s, ε one hard ψ, and every adaptive circuit with any number a of ancillas; reason: the theorem's own quantifier order; the proof's two hard families give one state whose bound is at least half the sum
--   - encoding: s-sparse n-qubit state Σ_{x<s} α_x|a_x⟩ with distinct a_x, Σ|α_x|² = 1 → a unit vector ψ on Qubits n with at most s nonzero amplitudes; reason: the same set of states (p. 23 and the support notation of p. 9)
--   - encoding: 'prepared up to trace-distance error ε' (p. 10) → on n + a wires from |0^{n+a}⟩: ½‖output − |ψ⟩⟨ψ| ⊗ |0^a⟩⟨0^a|‖₁ ≤ ε (PrepWithin); reason: the paper's preparation convention; the ancillas must come back clean
--   - reading: O(·), Ω(·), Θ(·) and log → absolute constants quantified before every parameter; log is log₂ (Real.logb 2); reason: the paper's O/Ω are uniform absolute constants and its logarithms are base 2 (s̄ = 2^{⌈log s⌉}, log₂|C|)
--   - encoding: Clifford+T circuits: Clifford gates, T gates and clean ancillas in |0⟩ (Definition 2.1, p. 10) → circuits over the gate set {H, S, CNOT, T} (the published CliffordTS); unitary circuits are gate lists, adaptive circuits finite measurement trees (the published AdaptiveCircuit); reason: H, S, CNOT generate every Clifford unitary up to a global phase, which neither a channel nor a T count sees; T† = T S³ costs one T gate; measurement trees of finite depth are the paper's model (p. 10)
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, Theorem 5.5, p. 39

import Mathlib
import Definitions.hex_f6.hex_b3.Def_SparseTCount_Circuits

namespace SparseTCount

open QAlgorithms

/-- Theorem 5.5 (arXiv:2607.28260v2, p. 39). There is an absolute constant `c > 0` such that for
`n ≥ 2`, `4 ≤ s ≤ 2^n` and `0 < ε ≤ 1/64` there is an `n`-qubit unit vector `|ψ⟩` with at most `s`
nonzero amplitudes such that every adaptive Clifford+T circuit (any number of ancillas and
measurements) preparing `|ψ⟩` from `|0^n⟩|0^a⟩` within trace-distance error `ε` has expected T count
at least `c (min{s, √(s log₂(2^{n+1}/s))} + √(s log₂(1/ε)) + log₂(1/ε))`. -/
theorem theorem_5_5 :
    ∃ c : ℝ, 0 < c ∧
      ∀ n s : ℕ, 2 ≤ n → 4 ≤ s → s ≤ 2 ^ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 64 →
        ∃ ψ : Qubits n → ℂ, IsUnitVec ψ ∧ (vecSupp ψ).card ≤ s ∧
          ∀ (a : ℕ) (A : ACircuit (n + a)), PrepWithin (A.apply (zeroDM (n + a))) ψ ε →
            c * (min (s : ℝ) (Real.sqrt (s * Real.logb 2 ((2 : ℝ) ^ (n + 1) / s))) +
              Real.sqrt (s * Real.logb 2 (1 / ε)) + Real.logb 2 (1 / ε)) ≤
              A.expT (zeroDM (n + a)) := by sorry

end SparseTCount
