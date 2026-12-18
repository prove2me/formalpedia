-- Prove2me | Theorems.hex_70.hex_bb.Thm_QCircuitGrowth_eq_9
-- name    : QCircuitGrowth.eq_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:58.690569+00:00
-- url     : https://prove2.me/theorems/70bbf8fd-5dc1-5d8f-ad2e-d52ddec78451
-- title:
--   Eq. (9) — $d^B(k)>c_2k$ for $1\le k\le 2^{2n}$ (corrected: $k\ge1$)
-- statement:
--   Let $r=\lfloor\log_2 k\rfloor$.
--
--   1. For every $n$, every architecture $B$, every $c_1\in\mathbb N$ and every $1\le k\le 2^{2n}$:
--   $$d^B(k)\ge d^B(2^r),\qquad d^B(2^j)\ge\tfrac12\,d^B(2^{j+1})\ \ (r\le j<2n+c_1),\qquad d^B(2^r)\ge\frac{d^B(2^{2n+c_1})}{2^{2n+c_1-r}}.$$
--   2. There is a constant $c_2>0$ such that for every $n\ge2$, every architecture $B$ whose one-block set $U^B(1)$ contains all two-qubit gates, and every $1\le k\le 2^{2n}$,
--   $$d^B(k)>c_2\,k.$$
--
--   Part 2 is the linear lower bound on the dimension of $U^B(k)$ that the second proof compares with the dimension of the low-complexity gates.
--
--   **Formalization Note** The divisions of part 1 are written multiplicatively ($2\,d^B(2^j)\ge d^B(2^{j+1})$ and $2^{2n+c_1-r}\,d^B(2^r)\ge d^B(2^{2n+c_1})$). Part 2 states that $d^B(k)$ is a natural number $d$ with $c_2k<d$.
--
--   Differences from the source:
--   - correction: for all k ≤ 2^{2n} → for all k with 1 ≤ k ≤ 2^{2n}; reason: boundary convention: r = ⌊log₂ k⌋ is undefined at k = 0, and at k = 0 the claim fails (U^B(0) = {𝟙}, so d^B(0) = 0 and C(F_0) = 0 = ⌊c·0⌋); the paper's k counts blocks, so k ≥ 1 is the intended domain; excluded case: k = 0 only
--   - generalization: chain stated for the constant c_1 of Eq. (8) → chain (part 1) stated for every natural number c_1, without Eq. (8) as hypothesis; reason: the chain uses only monotonicity and Eq. (7); it specializes to the c_1 of Eq. (8)
--   - encoding: d^B(2^{r+1})/2 and d^B(2^{2n+c_1})/2^{2n+c_1−r} → 2 • d^B(2^j) ≥ d^B(2^{j+1}) and 2^{2n+c_1−r} • d^B(2^r) ≥ d^B(2^{2n+c_1}) in WithBot ℕ∞; reason: dividing by a positive number is equivalent to multiplying the other side; r ≤ 2n so 2n + c_1 − r is a true natural difference
--   - reading: n-qubit gates built from two-qubit gates; 'as long as U^B(1) contains all two-qubit gates'; 'c (and c_1, c_2) is a constant' → hypotheses 2 ≤ n and TwoQubitGates n ⊆ U^B(1); the constant is quantified before n, B and k; reason: the standing assumptions of Section III (p. 2); a constant depending on n or B would make 'linear growth' vacuous
--   - encoding: d^B(k) > c_2 k → ∃ d : ℕ, d^B(k) = d ∧ c_2·k < d; reason: the dimension of the nonempty set U^B(k) is a natural number; the real comparison is made on it
--   - encoding: semialgebraic dimension of a set A ⊆ SU(2^n) → Krull dimension of ℝ[X]/I(A), I(A) the real polynomials in the real and imaginary parts of the entries vanishing on A, valued in WithBot ℕ∞; reason: this is the dimension of a semialgebraic set (Bochnak–Coste–Roy, Def. 2.8.1) and equals the dimension of its Zariski closure, as the paper notes citing [5]; same values
--   - generalization: n-qubit gates built from two-qubit gates, so n ≥ 2 (standing assumption, p. 1) → part (a) for every n ∈ ℕ (part (b) keeps 2 ≤ n); reason: for n ≤ 1 there are no two-qubit gates, every architecture has no slots and U^B(k) = U(0) = {𝟙}; the statement holds there as well and specializes to the source for n ≥ 2
-- source:
--   Zhi Li, Short Proofs of Linear Growth of Quantum Circuit Complexity, arXiv:2205.05668v1, Eq. (9), p. 2

import Mathlib
import Definitions.hex_b3.hex_fc.Def_QCircuitGrowth_Gates
import Definitions.hex_d9.hex_30.Def_QCircuitGrowth_Dimension

namespace QCircuitGrowth

/-- Eq. (9) (arXiv:2205.05668v1, p. 2). With `r = ⌊log₂ k⌋`:
(a) for every `c₁` and `1 ≤ k ≤ 2^{2n}`,
`d^B(k) ≥ d^B(2^r)`, `d^B(2^j) ≥ d^B(2^{j+1})/2` for `r ≤ j < 2n + c₁`, and
`d^B(2^r) ≥ d^B(2^{2n+c₁}) / 2^{2n+c₁−r}` (divisions written as multiplications);
(b) there is a constant `c₂ > 0` such that for every `n ≥ 2`, every architecture `B` with all
two-qubit gates in `U^B(1)` and every `1 ≤ k ≤ 2^{2n}`, `d^B(k) > c₂ k`. -/
theorem eq_9 :
    (∀ (n : ℕ) (B : Architecture n) (c₁ k : ℕ), 1 ≤ k → k ≤ 2 ^ (2 * n) →
      dimB B (2 ^ Nat.log 2 k) ≤ dimB B k ∧
      (∀ j : ℕ, Nat.log 2 k ≤ j → j < 2 * n + c₁ →
        dimB B (2 ^ (j + 1)) ≤ 2 • dimB B (2 ^ j)) ∧
      dimB B (2 ^ (2 * n + c₁)) ≤ 2 ^ (2 * n + c₁ - Nat.log 2 k) • dimB B (2 ^ Nat.log 2 k)) ∧
    (∃ c₂ : ℝ, 0 < c₂ ∧ ∀ n : ℕ, 2 ≤ n → ∀ B : Architecture n, TwoQubitGates n ⊆ UB B 1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ (2 * n) →
        ∃ d : ℕ, dimB B k = (d : WithBot ℕ∞) ∧ c₂ * k < d) := by sorry

end QCircuitGrowth
