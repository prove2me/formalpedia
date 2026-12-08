-- Prove2me | Theorems.hex_58.hex_27.Thm_CovariantLearning_proposition_31
-- name    : CovariantLearning.proposition_31
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:01:33.49936+00:00
-- url     : https://prove2.me/theorems/58277ff9-aee3-5170-823c-67494cfce7b5
-- title:
--   Proposition 31 — Θ_d scalings of K, C, C′, D, D′, D″ for G = S_k
-- statement:
--   **Proposition 31** (asymptotics of the permutation parameters), arXiv:2609.39280v1, p. 92. Fix `d ≥ 2`. For `G = S_k` with `m_λ = m^{(d)}_λ`, `M_λ = m^{(d³)}_λ` (`λ ⊢_d k`), `d_I = d^k`, `L = |Y^d_k|`, as `k → ∞`: `K = Θ_d(k^{(d-1)(d+2)/2})`, `C, C′ = Θ_d(k^{d⁴-(d²+1)/2})`, `D, D′, D″ = Θ_d(k^{d⁴-1})`.
--
--   Differences from the source:
--   - reading: Landau notation O, Θ, Ω (and poly, polylog) → explicit existential constants chosen before every parameter they do not carry as a subscript; reason: Sec. 2.1 convention for O_x; poly/polylog read as C·(sum of the arguments + 2)^c resp. C·(log(…))^c
--   - encoding: parameters with d_I = d^k and L = |Y^d_k| → d_I = Σ_λ d_λ m^{(d)}_λ and L = #{λ : m^{(d)}_λ > 0} (Eqs. (124)-(125)); reason: equal by Schur–Weyl duality (every λ ⊢_d k has m^{(d)}_λ > 0)
-- source:
--   arXiv:2609.39280v1, Proposition 31, p. 92

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_09.hex_47.Def_CovariantLearning_SchurWeyl

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Proposition 31** (asymptotics of the permutation parameters), arXiv:2609.39280v1, p. 92. Fix
`d ≥ 2`. For `G = S_k` with `m_λ = m^{(d)}_λ`, `M_λ = m^{(d³)}_λ` (`λ ⊢_d k`), `d_I = d^k`,
`L = |Y^d_k|`, as `k → ∞`: `K = Θ_d(k^{(d-1)(d+2)/2})`, `C, C′ = Θ_d(k^{d⁴-(d²+1)/2})`,
`D, D′, D″ = Θ_d(k^{d⁴-1})`. -/
theorem proposition_31 (d : ℕ) (hd : 2 ≤ d) :
    ∃ (k₀ : ℕ) (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ k : ℕ, k₀ ≤ k →
      let dim : QAlgorithms.Schur.Partition d k → ℕ := dimS
      let m : QAlgorithms.Schur.Partition d k → ℕ := multU
      let M : QAlgorithms.Schur.Partition d k → ℕ := multU3
      (c * (k : ℝ) ^ (((d : ℝ) - 1) * (d + 2) / 2) ≤ parK m ∧ parK m ≤ C * (k : ℝ) ^ (((d : ℝ) - 1) * (d + 2) / 2)) ∧
      (c * (k : ℝ) ^ ((d : ℝ) ^ 4 - ((d : ℝ) ^ 2 + 1) / 2) ≤ parC dim m M ∧ parC dim m M ≤ C * (k : ℝ) ^ ((d : ℝ) ^ 4 - ((d : ℝ) ^ 2 + 1) / 2)) ∧
      (c * (k : ℝ) ^ ((d : ℝ) ^ 4 - ((d : ℝ) ^ 2 + 1) / 2) ≤ parC' dim m M ∧ parC' dim m M ≤ C * (k : ℝ) ^ ((d : ℝ) ^ 4 - ((d : ℝ) ^ 2 + 1) / 2)) ∧
      (c * (k : ℝ) ^ ((d : ℝ) ^ 4 - 1) ≤ parD m M ∧ parD m M ≤ C * (k : ℝ) ^ ((d : ℝ) ^ 4 - 1)) ∧
      (c * (k : ℝ) ^ ((d : ℝ) ^ 4 - 1) ≤ parD' m M ∧ parD' m M ≤ C * (k : ℝ) ^ ((d : ℝ) ^ 4 - 1)) ∧
      (c * (k : ℝ) ^ ((d : ℝ) ^ 4 - 1) ≤ parD'' m M ∧ parD'' m M ≤ C * (k : ℝ) ^ ((d : ℝ) ^ 4 - 1)) := by sorry

end CovariantLearning
