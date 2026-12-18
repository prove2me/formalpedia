-- Prove2me | Theorems.hex_a8.hex_85.Thm_FullNonlocality_equal_tail_remark
-- name    : FullNonlocality.equal_tail_remark
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:47:15.67242+00:00
-- url     : https://prove2.me/theorems/a885f9d6-3911-5d88-bf70-ab1043d5b303
-- title:
--   Equal-tail remark — for $\lambda_1=\dots=\lambda_{d-1}$ the condition is $\lambda_0>(d-1)/d$; for $d=3$, $\lambda_0>2/3$ gives nonzero local content
-- statement:
--   (i) Let $d\ge2$ and $\lambda_0,\lambda_1\in\mathbb R$ with $\lambda_0+\lambda_1(d-1)=1$ (the case $\lambda_1=\dots=\lambda_{d-1}$). Then $\lambda_0>\lambda_1(d-1)^2$ if and only if $\lambda_0>(d-1)/d$.
--
--   (ii) Let $\lambda_1\ge0$, $\lambda_0+2\lambda_1=1$ and $\lambda_0>2/3$. Then the state $|\psi\rangle=\sqrt{\lambda_0}|00\rangle+\sqrt{\lambda_1}(|11\rangle+|22\rangle)$ has nonzero local content under projective measurements: for every finite Bell scenario and all projective measurements of Alice and Bob on $\mathbb C^3$, the distribution $p_Q$ has $\mathrm{LC}(p_Q)>0$.
--
--   Differences from the source:
--   - generalization: (i) for Schmidt coefficients λ_0, λ_1 ≥ 0 with λ_1 = ⋯ = λ_{d−1} → (i) for all real λ_0, λ_1 with λ_0 + λ_1(d − 1) = 1; reason: the equivalence is algebra on this constraint and uses no sign condition; Schmidt coefficients are an instance
--   - encoding: "has a nonzero local content" (smallest local content over projective measurements) → 0 < LC(p_Q) for every finite scenario with projective measurements; reason: per-distribution form of the state's local content; the paper's analytic proof (Result 3) gives a uniform bound, which is also the content of Result 3
-- source:
--   Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, Equal-tail remark (Sec. VI, after Result 3), p. 8

import Mathlib
import Definitions.hex_81.hex_76.Def_FullNonlocality_QuantumBehaviour
import Definitions.hex_f6.hex_58.Def_FullNonlocality_Schmidt

set_option autoImplicit false

namespace FullNonlocality

/-- Equal-tail remark (arXiv:2604.26605v1, Sec. VI, after Result 3, p. 8): (i) if
`λ_1 = ⋯ = λ_{d−1}`, so that `λ_0 + λ_1 (d − 1) = 1`, the condition `λ_0 > λ_1 (d − 1)²` is
equivalent to `λ_0 > (d − 1)/d`; (ii) for `d = 3` the state
`√λ_0 |00⟩ + √λ_1 (|11⟩ + |22⟩)` (`λ_1 ≥ 0`) with `λ_0 > 2/3` has nonzero local content under
projective measurements (Scarani's numerical observation). Clause (i) holds for all real `λ_0, λ_1`
with `λ_0 + λ_1 (d − 1) = 1`. -/
theorem equal_tail_remark :
    (∀ (d : ℕ) (l0 l1 : ℝ), 2 ≤ d → l0 + l1 * ((d : ℝ) - 1) = 1 →
      (l1 * ((d : ℝ) - 1) ^ 2 < l0 ↔ ((d : ℝ) - 1) / d < l0)) ∧
    (∀ l0 l1 : ℝ, 0 ≤ l1 → l0 + 2 * l1 = 1 → 2 / 3 < l0 →
      ∀ (n n' mA mB : ℕ) (A : Fin n → Fin mA → Matrix (Fin 3) (Fin 3) ℂ)
        (B : Fin n' → Fin mB → Matrix (Fin 3) (Fin 3) ℂ),
        (∀ x, IsProjectiveMeas (A x)) → (∀ y, IsProjectiveMeas (B y)) →
        0 < localContent (quantumBehaviour (pureState (schmidtVec ![l0, l1, l1])) A B)) := by sorry

end FullNonlocality
