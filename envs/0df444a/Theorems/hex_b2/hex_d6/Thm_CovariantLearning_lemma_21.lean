-- Prove2me | Theorems.hex_b2.hex_d6.Thm_CovariantLearning_lemma_21
-- name    : CovariantLearning.lemma_21
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:57:48.049011+00:00
-- url     : https://prove2.me/theorems/b2d6dfc5-0562-5a62-b667-309bcf194f8a
-- title:
--   Lemma 21 — grid comparison ‖J_M S_M f − f‖₂ ≤ h√(2t+1)‖f‖₂ on span{φ₀,…,φ_t}
-- statement:
--   **Lemma 21** (grid comparison), arXiv:2609.39280v1, p. 48. For a power-of-two grid size `M ≥ 2`, `h = √(2π/M)`, and `f ∈ span{φ₀, …, φ_t}` with coefficients in a Hilbert space `ℂ^r`, `‖J_M S_M f - f‖₂ ≤ h √(2t + 1) ‖f‖₂` (stated for the squared norms).
--
--   Differences from the source:
--   - encoding: f ∈ span{φ_0,…,φ_t} with Hilbert-space-valued coefficients; ‖J_M S_M f − f‖₂ ≤ h√(2t+1)‖f‖₂ → coefficients in ℂ^r (every r); the inequality for the squared L² norms; reason: the t+1 coefficients span a finite-dimensional subspace; squaring is equivalent for nonnegative quantities
-- source:
--   arXiv:2609.39280v1, Lemma 21, p. 48

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_75.hex_bd.Def_CovariantLearning_Bosonic

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Lemma 21** (grid comparison), arXiv:2609.39280v1, p. 48. For a power-of-two grid size
`M ≥ 2`, `h = √(2π/M)`, and `f ∈ span{φ₀, …, φ_t}` with coefficients in a Hilbert space `ℂ^r`,
`‖J_M S_M f - f‖₂ ≤ h √(2t + 1) ‖f‖₂` (stated for the squared norms). -/
theorem lemma_21 (t M : ℕ) (hM : ∃ e : ℕ, 1 ≤ e ∧ M = 2 ^ e) (r : ℕ)
    (cs : Fin (t + 1) → (Fin r → ℂ)) :
    let f : ℝ → (Fin r → ℂ) := fun x => ∑ n : Fin (t + 1), ((hermiteFn n x : ℝ) : ℂ) • cs n
    ∫⁻ x : ℝ, ENNReal.ofReal (∑ k, Complex.normSq (gridSampleEmbed M f x k - f x k)) ≤
      ENNReal.ofReal (gridH M ^ 2 * (2 * t + 1)) *
        ∫⁻ x : ℝ, ENNReal.ofReal (∑ k, Complex.normSq (f x k)) := by sorry

end CovariantLearning
