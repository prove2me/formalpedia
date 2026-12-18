-- Prove2me | Theorems.hex_73.hex_e3.Thm_QCircuitGrowth_eq_8
-- name    : QCircuitGrowth.eq_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:47.202708+00:00
-- url     : https://prove2.me/theorems/73e30089-ef32-5b07-8ead-fd5743d29cd5
-- title:
--   Eq. (8) — $d^B(2^{2n+c_1})\ge\dim SU(2^n)=2^{2n}-1$
-- statement:
--   There is a constant $c_1\in\mathbb N$ such that for every $n\ge2$ and every architecture $B$ whose one-block set $U^B(1)$ contains all two-qubit gates (every $u\in SU(4)$ on every ordered pair of distinct qubits),
--
--   $$d^B\!\left(2^{2n+c_1}\right)\ge\dim SU(2^n),$$
--
--   and for every $n$,
--
--   $$\dim SU(2^n)=2^{2n}-1.$$
--
--   The first inequality expresses that $O(2^{2n})$ two-qubit gates synthesize every $n$-qubit gate; it is the upper anchor of the chain in Eq. (9).
--
--   Differences from the source:
--   - reading: n-qubit gates built from two-qubit gates; 'as long as U^B(1) contains all two-qubit gates'; 'c (and c_1, c_2) is a constant' → hypotheses 2 ≤ n and TwoQubitGates n ⊆ U^B(1); the constant is quantified before n, B and k; reason: the standing assumptions of Section III (p. 2); a constant depending on n or B would make 'linear growth' vacuous
--   - encoding: semialgebraic dimension of a set A ⊆ SU(2^n) → Krull dimension of ℝ[X]/I(A), I(A) the real polynomials in the real and imaginary parts of the entries vanishing on A, valued in WithBot ℕ∞; reason: this is the dimension of a semialgebraic set (Bochnak–Coste–Roy, Def. 2.8.1) and equals the dimension of its Zariski closure, as the paper notes citing [5]; same values
--   - generalization: n-qubit gates built from two-qubit gates, so n ≥ 2 (standing assumption, p. 1) → second clause dim SU(2^n) = 2^{2n} − 1 for every n ∈ ℕ (first clause keeps 2 ≤ n); reason: SU(2^n) has real dimension 4^n − 1 for every n (n = 0: the one-point group, dimension 0); specializes to the source for n ≥ 2
-- source:
--   Zhi Li, Short Proofs of Linear Growth of Quantum Circuit Complexity, arXiv:2205.05668v1, Eq. (8), p. 2

import Mathlib
import Definitions.hex_b3.hex_fc.Def_QCircuitGrowth_Gates
import Definitions.hex_d9.hex_30.Def_QCircuitGrowth_Dimension

namespace QCircuitGrowth

/-- Eq. (8) (arXiv:2205.05668v1, p. 2). There is a constant `c₁` such that for every `n ≥ 2` and every
architecture `B` whose one-block set `U^B(1)` contains all two-qubit gates,
`d^B(2^{2n+c₁}) ≥ dim SU(2^n)`; and `dim SU(2^n) = 2^{2n} − 1`. -/
theorem eq_8 :
    (∃ c₁ : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ B : Architecture n, TwoQubitGates n ⊆ UB B 1 →
      dimSet (SUset n) ≤ dimB B (2 ^ (2 * n + c₁))) ∧
    (∀ n : ℕ, dimSet (SUset n) = ((2 ^ (2 * n) - 1 : ℕ) : WithBot ℕ∞)) := by sorry

end QCircuitGrowth
