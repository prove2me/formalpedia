-- Prove2me | Theorems.hex_5d.hex_2a.Thm_SparseTCount_theorem_4_2
-- name    : SparseTCount.theorem_4_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:38.344105+00:00
-- url     : https://prove2.me/theorems/5d2af930-aea3-5901-bf54-64faa3f1405a
-- title:
--   Theorem 4.2 — sparse state preparation with $O(\min\{s,\sqrt{s\log(2^{n+1}/s)}\}+\sqrt{s\log(1/\varepsilon)}+\log(1/\varepsilon))$ T gates
-- statement:
--   There is an absolute constant $C$ such that for all $n$, $1\le s\le2^n$, $0<\varepsilon\le1$ and every $n$-qubit state $|\psi\rangle$ with at most $s$ nonzero amplitudes, a unitary Clifford+T circuit with $a$ clean ancillas prepares $|\psi\rangle$ from $|0^n\rangle$ within trace-distance error $\varepsilon$,
--   $$\tfrac12\big\|W\big(|0^{n+a}\rangle\langle0^{n+a}|\big)W^\dagger-|\psi\rangle\langle\psi|\otimes|0^a\rangle\langle0^a|\big\|_1\le\varepsilon,$$
--   using at most
--   $$C\Big(\min\Big\{s,\sqrt{s\log_2(2^{n+1}/s)}\Big\}+\sqrt{s\log_2(1/\varepsilon)}+\log_2(1/\varepsilon)\Big)$$
--   $T$ gates.
--
--   Theorem 5.5 shows this is optimal for $4\le s\le2^n$ and $\varepsilon\le1/64$.
--
--   Differences from the source:
--   - reading: 'Any s-sparse n-qubit state … error ε' (no range for s and ε) → 1 ≤ s ≤ 2^n and 0 < ε ≤ 1; reason: §4.1 (p. 23) writes the state as Σ_{x<s} α_x|a_x⟩ with distinct a_x ∈ {0,1}^n and Σ|α_x|² = 1, so 1 ≤ s ≤ 2^n; for ε > 1 the term log(1/ε) is negative and the bound would be negative (false for s = 1, ε > 2), so ε ≤ 1 is the intended range (at ε = 1 every state is within trace distance 1 of |0^n⟩)
--   - reading: 'prepared … by a Clifford+T circuit' → a unitary Clifford+T circuit; reason: Table 1 caption: 'All upper bounds use unitary circuits'; the proof composes unitary steps (p. 26)
--   - encoding: s-sparse n-qubit state Σ_{x<s} α_x|a_x⟩ with distinct a_x, Σ|α_x|² = 1 → a unit vector ψ on Qubits n with at most s nonzero amplitudes; reason: the same set of states (p. 23 and the support notation of p. 9)
--   - encoding: 'prepared up to trace-distance error ε' (p. 10) → on n + a wires from |0^{n+a}⟩: ½‖output − |ψ⟩⟨ψ| ⊗ |0^a⟩⟨0^a|‖₁ ≤ ε (PrepWithin); reason: the paper's preparation convention; the ancillas must come back clean
--   - reading: O(·), Ω(·), Θ(·) and log → absolute constants quantified before every parameter; log is log₂ (Real.logb 2); reason: the paper's O/Ω are uniform absolute constants and its logarithms are base 2 (s̄ = 2^{⌈log s⌉}, log₂|C|)
--   - encoding: Clifford+T circuits: Clifford gates, T gates and clean ancillas in |0⟩ (Definition 2.1, p. 10) → circuits over the gate set {H, S, CNOT, T} (the published CliffordTS); unitary circuits are gate lists, adaptive circuits finite measurement trees (the published AdaptiveCircuit); reason: H, S, CNOT generate every Clifford unitary up to a global phase, which neither a channel nor a T count sees; T† = T S³ costs one T gate; measurement trees of finite depth are the paper's model (p. 10)
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, Theorem 4.2, p. 23

import Mathlib
import Definitions.hex_f6.hex_b3.Def_SparseTCount_Circuits

namespace SparseTCount

open QAlgorithms
open scoped Matrix

/-- Theorem 4.2 (arXiv:2607.28260v2, p. 23). There is an absolute constant `C` such that for every
`1 ≤ s ≤ 2^n`, every `0 < ε ≤ 1` and every `n`-qubit unit vector `|ψ⟩` with at most `s` nonzero
amplitudes, a unitary Clifford+T circuit with clean ancillas prepares `|ψ⟩` from `|0^n⟩` within
trace-distance error `ε` using at most
`C (min{s, √(s log₂(2^{n+1}/s))} + √(s log₂(1/ε)) + log₂(1/ε))` T gates. -/
theorem theorem_4_2 :
    ∃ C : ℝ, ∀ n s : ℕ, 1 ≤ s → s ≤ 2 ^ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ ψ : Qubits n → ℂ, IsUnitVec ψ → (vecSupp ψ).card ≤ s →
        ∃ (a : ℕ) (W : UCircuit (n + a)),
          PrepWithin (W.unitary * zeroDM (n + a) * (W.unitary)ᴴ) ψ ε ∧
          (tCount W : ℝ) ≤ C * (min (s : ℝ) (Real.sqrt (s * Real.logb 2 ((2 : ℝ) ^ (n + 1) / s))) +
            Real.sqrt (s * Real.logb 2 (1 / ε)) + Real.logb 2 (1 / ε)) := by sorry

end SparseTCount
