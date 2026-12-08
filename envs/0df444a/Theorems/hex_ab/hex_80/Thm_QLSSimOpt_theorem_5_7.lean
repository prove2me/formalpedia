-- Prove2me | Theorems.hex_ab.hex_80.Thm_QLSSimOpt_theorem_5_7
-- name    : QLSSimOpt.theorem_5_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:50.999657+00:00
-- url     : https://prove2.me/theorems/ab8058ee-9e34-5ef0-8c68-b691e6a640de
-- title:
--   Theorem 5.7 — one QLS algorithm with O(κ log(1/ε)) U_A-queries and O(κ/(α‖A⁻¹b‖)) U_b-queries simultaneously, with gate and qubit bounds
-- statement:
--   There is an absolute constant $C>0$ such that for all $d\ge1$, $a\ge0$, $\alpha>0$, $\kappa\ge2$, $\hat s>0$ and $0<\varepsilon<1/2$ there is one quantum query algorithm $\mathcal A$ (oracles $U_A$ on $a+\lceil\log_2 d\rceil$ qubits and $U_b$ on $\lceil\log_2 d\rceil$ qubits, output on the data register) such that for every invertible $A\in\mathbb C^{d\times d}$, unit $b\in\mathbb C^d$, exact $(\alpha,a,0)$-block-encoding $U_A$ of $A$ and unitary $U_b$ with $U_b|0\rangle=|b\rangle$, satisfying $\alpha\|A^{-1}\|\le\kappa$ and the relaxed estimate promise $3\alpha\|A^{-1}b\|/8\le\hat s\le5\alpha\|A^{-1}b\|/2$ (which contains the factor-two promise $\alpha\|A^{-1}b\|/2\le\hat s\le2\alpha\|A^{-1}b\|$):
--   * $\mathcal A$ succeeds with probability at least $2/3$;
--   * conditioned on success its output on the data register is a pure state $|\tilde x\rangle$ with $\|\tilde x-A^{-1}b/\|A^{-1}b\|\|\le\varepsilon$;
--   * every run makes at most $C\kappa\log(1/\varepsilon)$ queries to $U_A$ and at most $C\kappa/(\alpha\|A^{-1}b\|)$ queries to $U_b$;
--   * $\mathcal A$ has at most $C\big(\kappa(a+1)\log(1/\varepsilon)+\kappa(1+\log d)/(\alpha\|A^{-1}b\|)\big)$ extra one- and two-qubit gates on every path;
--   * $\mathcal A$ uses at most $C(\log d+a+\log\kappa)$ qubits.
--
--   Differences from the source:
--   - reading: O(·) / Ω(·) bounds and "absolute constant" → one absolute constant (C > 0, or c > 0 for Ω) chosen before every parameter and before the instance; reason: standard absolute-constant reading of the asymptotic notation (pp. 6-33); never a per-parameter constant
--   - reading: "there is a quantum algorithm that, given query access to U_A, U_b, κ, ŝ, ε, …" → one algorithm chosen from the classical parameters (d, a, α, κ, ŝ, ε) only, then every instance (A, b, U_A, U_b); reason: the algorithm receives the oracles as black boxes and the numbers as classical input (Problem 2.2, p. 6); the proof fixes the circuit from κ, ŝ, ε (pp. 11, 24)
--   - reading: "quantum algorithm" with queries, extra one- and two-qubit gates and qubits (§2.3, p. 8; Section 6, p. 25) → `QueryAlg`: a finite tree of extra gates (any one- or two-qubit unitary), queries (U_A, U_b, their adjoints, each possibly controlled by one wire; one query each), single-wire computational-basis measurements selecting the subtree, and leaves with a classical flag and output wires; Q_A, Q_b = `queries` = the largest count in any run of positive probability on the given oracles; extra gates = `maxGates` (largest over all root-to-leaf paths); qubits = `N`; reason: the resource conventions of §2.3 and the run-wise query counts of Section 6; adaptive algorithms with intermediate measurements and heralded flags are all instances
--   - reading: "outputs |x̃⟩ with probability at least 2/3 such that ‖x̃ − A⁻¹b/‖A⁻¹b‖‖ ≤ ε" → heralded success probability ≥ 2/3, and the conditional output density matrix on the data register equals |x̃⟩⟨x̃| for some x̃ with ‖x̃ − embedded A⁻¹b/‖A⁻¹b‖‖ ≤ ε; reason: the proof returns the first accepted run and every accepted run leaves D in the same pure state (p. 24); x̃ may carry any phase
--   - reading: C^d stored on a ⌈log₂ d⌉-qubit data register with zero amplitudes on unused basis states (§2.1, p. 6); Definition 2.1 for d not a power of two left implicit → `dataEmb d` places index j at the bit string of j; `IsBlockEncOn`: U unitary, α > 0, δ ≥ 0, the signal-zero block maps the embedded C^d and the unused basis states each into itself, and ‖A − α·(block on C^d)‖ ≤ δ; `IsStatePrepOn`: U_b|0ⁿ⟩ = |b⟩ zero-padded; reason: the paper does not say what the block does on padding states; for d = 2ⁿ the invariance clause is empty and this is literally Definition 2.1 and Problem 2.2
--   - encoding: log (natural, §2.1) → `Real.log`; log(1/ε) > log 2 > 0 on 0 < ε < 1/2, log d = 0 at d = 1, log κ ≥ log 2; reason: same values on the stated domains
--   - encoding: two sentences: the factor-two promise, and "the same conclusions hold under the relaxed estimate promise 3α‖A⁻¹b‖/8 ≤ ŝ ≤ 5α‖A⁻¹b‖/2" → one statement under the relaxed promise; reason: the relaxed window contains the factor-two window, so the one statement carries both sentences
--   - encoding: "O(log d + a + log κ) qubits besides the oracle workspaces" → the algorithm's qubit count N ≤ C(log d + a + log κ); reason: the model's oracles act on the algorithm's own a + n wires and have no hidden workspace
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, Theorem 5.7, p. 24

import Mathlib
import Definitions.hex_12.hex_f4.Def_QLSSimOpt_Problem

set_option autoImplicit false

open QAlgorithms Matrix
open scoped ComplexConjugate

namespace QLSSimOpt

/-- Theorem 5.7 (simultaneously optimal oracle complexity), arXiv:2609.33686v1, p. 24, under the
relaxed estimate promise `3α‖A⁻¹b‖/8 ≤ ŝ ≤ 5α‖A⁻¹b‖/2` (which contains the factor-two promise).
One absolute constant `C`; for all classical parameters `d, a, α, κ, ŝ, ε` one algorithm `𝒜`; for
every input: success probability `≥ 2/3`, conditional output a pure state `|x̃⟩` with
`‖x̃ − A⁻¹b/‖A⁻¹b‖‖ ≤ ε`, at most `Cκ log(1/ε)` queries to `U_A` and `Cκ/(α‖A⁻¹b‖)` queries to `U_b`
in every run, at most `C(κ(a+1) log(1/ε) + κ(1 + log d)/(α‖A⁻¹b‖))` extra gates and at most
`C(log d + a + log κ)` qubits. -/
theorem theorem_5_7 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d a : ℕ) (α κ ŝ ε : ℝ), 1 ≤ d → 0 < α → 2 ≤ κ → 0 < ŝ → 0 < ε → ε < 1 / 2 →
        ∃ 𝒜 : QLSAlg a (Nat.clog 2 d),
          ∀ (A : Matrix (Fin d) (Fin d) ℂ) (b : EuclideanSpace ℂ (Fin d))
            (UA : Matrix (Qubits a × Qubits (Nat.clog 2 d)) (Qubits a × Qubits (Nat.clog 2 d)) ℂ)
            (Ub : Matrix (Qubits (Nat.clog 2 d)) (Qubits (Nat.clog 2 d)) ℂ),
            IsUnit A → ‖b‖ = 1 → IsBlockEncOn (dataEmb d) α 0 UA A →
            IsStatePrepOn (dataEmb d) Ub b → α * specNorm A⁻¹ ≤ κ →
            3 * (α * ‖act A⁻¹ b‖) / 8 ≤ ŝ → ŝ ≤ 5 * (α * ‖act A⁻¹ b‖) / 2 →
            2 / 3 ≤ 𝒜.successProb (qlsOrc UA Ub) ∧
            (∃ xt : EuclideanSpace ℂ (Qubits (Nat.clog 2 d)),
              𝒜.condOutput (qlsOrc UA Ub) = pureDensity xt ∧ ‖xt - solutionState A b‖ ≤ ε) ∧
            (𝒜.queries (qlsOrc UA Ub) .mat : ℝ) ≤ C * κ * Real.log (1 / ε) ∧
            (𝒜.queries (qlsOrc UA Ub) .vec : ℝ) ≤ C * κ / (α * ‖act A⁻¹ b‖) ∧
            (𝒜.maxGates : ℝ) ≤ C * (κ * (a + 1) * Real.log (1 / ε) +
              κ * (1 + Real.log d) / (α * ‖act A⁻¹ b‖)) ∧
            (𝒜.N : ℝ) ≤ C * (Real.log d + a + Real.log κ) := by sorry

end QLSSimOpt
