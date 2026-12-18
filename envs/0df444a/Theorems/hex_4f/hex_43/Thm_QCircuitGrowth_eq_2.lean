-- Prove2me | Theorems.hex_4f.hex_43.Thm_QCircuitGrowth_eq_2
-- name    : QCircuitGrowth.eq_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:58.098263+00:00
-- url     : https://prove2.me/theorems/4f43ce74-dedc-504a-8bb6-b8f6af9595d0
-- title:
--   Eq. (2) — $d^B(k)\le 15k|B|$, hence $2^{2n}-1\le 15K|B|$
-- statement:
--   For every $n$, every architecture $B$ and every $k\ge0$, counting degrees of freedom gives
--
--   $$d^B(k)\le 15\,k\,|B|.$$
--
--   Consequently, if $K$ is the least integer such that $U^B(K)$ is Zariski dense in $SU(2^n)$, then
--
--   $$2^{2n}-1\le 15\,K\,|B|,$$
--
--   so $K$ is at least exponential in $n$ for architectures with $|B|$ subexponential.
--
--   Here $15=\dim SU(4)$.
--
--   Differences from the source:
--   - reading: 'Hence K is at least exponential in n' → for the least K with Zariski-dense U^B(K): 2^{2n} − 1 ≤ 15·K·|B| (natural numbers); reason: the precise content of the remark: d^B(K) = dim SU(2^n) = 2^{2n} − 1 combined with Eq. (2); 'exponential' is not formalized as an asymptotic statement
--   - encoding: semialgebraic dimension of a set A ⊆ SU(2^n) → Krull dimension of ℝ[X]/I(A), I(A) the real polynomials in the real and imaginary parts of the entries vanishing on A, valued in WithBot ℕ∞; reason: this is the dimension of a semialgebraic set (Bochnak–Coste–Roy, Def. 2.8.1) and equals the dimension of its Zariski closure, as the paper notes citing [5]; same values
--   - generalization: n-qubit gates built from two-qubit gates, so n ≥ 2 (standing assumption, p. 1) → every n ∈ ℕ; reason: for n ≤ 1 there are no two-qubit gates, every architecture has no slots and U^B(k) = U(0) = {𝟙}; the statement holds there as well and specializes to the source for n ≥ 2
-- source:
--   Zhi Li, Short Proofs of Linear Growth of Quantum Circuit Complexity, arXiv:2205.05668v1, Eq. (2), p. 1

import Mathlib
import Definitions.hex_b3.hex_fc.Def_QCircuitGrowth_Gates
import Definitions.hex_d9.hex_30.Def_QCircuitGrowth_Dimension

namespace QCircuitGrowth

/-- Eq. (2) (arXiv:2205.05668v1, p. 1). `d^B(k) ≤ 15 k |B|` for every `k`; hence, if `K` is the least
`k` such that `U^B(k)` is Zariski dense in `SU(2^n)`, then `2^{2n} − 1 ≤ 15 K |B|`
("K is at least exponential in n"). -/
theorem eq_2 {n : ℕ} (B : Architecture n) :
    (∀ k : ℕ, dimB B k ≤ ((15 * k * B.size : ℕ) : WithBot ℕ∞)) ∧
    (∀ K : ℕ, IsLeast {k | zariskiClosure (UB B k) = SUset n} K →
      2 ^ (2 * n) - 1 ≤ 15 * K * B.size) := by sorry

end QCircuitGrowth
