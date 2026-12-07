-- Prove2me | Theorems.hex_c9.hex_3f.Thm_SparseTCount_theorem_5_3
-- name    : SparseTCount.theorem_5_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:00.549585+00:00
-- url     : https://prove2.me/theorems/c93f4fd1-fd4d-5990-8481-eefd7f958545
-- title:
--   Theorem 5.3 — exact sparse QROM needs $\Omega(n+\min\{s,\sqrt{s(m+\log(2^{n+1}/s))}\})$ expected T gates
-- statement:
--   There is an absolute constant $c>0$ such that for all $n\ge2$, $m\ge2$ and $4\le s\le2^n$ there is a data vector $d:\{0,1\}^n\to\{0,1\}^m$ with $|\operatorname{supp}(d)|\le s$ such that every exact adaptive QROM implementation $\mathcal A$ of $d$ (error $0$ on all addresses; any ancillas and measurements) satisfies
--   $$T_{\mathcal H}(\mathcal A)\ \ge\ c\Big(n+\min\Big\{s,\sqrt{s\big(m+\log_2(2^{n+1}/s)\big)}\Big\}\Big).$$
--
--   This matches Theorem 3.2.
--
--   Differences from the source:
--   - reading: 'the adaptive T-count lower bound for the task is Ω(f)' → ∃ c > 0 (absolute) such that for the stated parameters there is a hard data vector d with |supp d| ≤ s, and every adaptive implementation of d (any number a of ancillas, any measurements) has T_H ≥ c f; reason: worst-case lower bound over s-sparse tables (Table 1 caption: 'worst-case T-count bounds'); the proof exhibits one hard table per parameter choice
--   - encoding: ‖E_d|_H − Φ_d‖_⋄ ≤ ε with ‖M‖_⋄ = sup_{k≥1} sup_{X≠0} ‖(M ⊗ I_k)(X)‖₁/‖X‖₁ (pp. 9, 12–13) → for every k ≥ 1 and every X supported on ℂ^k ⊗ H: ‖(id_k ⊗ E)(X) − (id_k ⊗ Φ)(X)‖₁ ≤ ε ‖X‖₁, Φ(X) = V X V† with V the partial isometry |x⟩|0^m⟩|0^a⟩ ↦ |x⟩|d_x⟩|0^a⟩; reason: the universal form of 'sup ≤ ε'; on operators supported on H, O_d X O_d† = V X V† for every unitary extension O_d; the reference system is written first, which does not change trace norms
--   - encoding: T_H(A) = sup_{ρ ∈ D(H)} T_ρ(A) (p. 10) → expTOn A B = sSup of the expected T counts over density operators ρ with P_H ρ = ρ; reason: the set is nonempty and bounded above by the worst-case T count of the finite tree, so sSup is the supremum
--   - reading: O(·), Ω(·), Θ(·) and log → absolute constants quantified before every parameter; log is log₂ (Real.logb 2); reason: the paper's O/Ω are uniform absolute constants and its logarithms are base 2 (s̄ = 2^{⌈log s⌉}, log₂|C|)
--   - encoding: Clifford+T circuits: Clifford gates, T gates and clean ancillas in |0⟩ (Definition 2.1, p. 10) → circuits over the gate set {H, S, CNOT, T} (the published CliffordTS); unitary circuits are gate lists, adaptive circuits finite measurement trees (the published AdaptiveCircuit); reason: H, S, CNOT generate every Clifford unitary up to a global phase, which neither a channel nor a T count sees; T† = T S³ costs one T gate; measurement trees of finite depth are the paper's model (p. 10)
--   - encoding: addresses x ∈ {0,1}^n, data d_x ∈ {0,1}^m, registers |x⟩|z⟩|0^a⟩ → Qubits n = Fin n → Bool; the basis state reg3 x z w = Fin.append (Fin.append x z) w on n + m + a wires; reason: notation only
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, Theorem 5.3, p. 38

import Mathlib
import Definitions.hex_c9.hex_a2.Def_SparseTCount_QROM

namespace SparseTCount

open QAlgorithms

/-- Theorem 5.3 (arXiv:2607.28260v2, p. 38). There is an absolute constant `c > 0` such that for
`n ≥ 2`, `m ≥ 2` and `4 ≤ s ≤ 2^n` some `s`-sparse data vector `d` forces every exact adaptive QROM
implementation of `d` (error `0`) to have expected T count, maximized over inputs in `H`, at least
`c (n + min{s, √(s(m + log₂(2^{n+1}/s)))})`. -/
theorem theorem_5_3 :
    ∃ c : ℝ, 0 < c ∧
      ∀ n m s : ℕ, 2 ≤ n → 2 ≤ m → 4 ≤ s → s ≤ 2 ^ n →
        ∃ d : DataVec n m, (supp d).card ≤ s ∧
          ∀ (a : ℕ) (A : ACircuit (n + m + a)), IsAdaptiveQROM A d Set.univ 0 →
            c * (n + min (s : ℝ) (Real.sqrt (s * (m + Real.logb 2 ((2 : ℝ) ^ (n + 1) / s))))) ≤
              expTOn A (qromInputs (m := m) (a := a) Set.univ) := by sorry

end SparseTCount
