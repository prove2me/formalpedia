-- Prove2me | Theorems.hex_cd.hex_7e.Thm_QSpeedupDepth_claim_8_1
-- name    : QSpeedupDepth.claim_8_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:12.84948+00:00
-- url     : https://prove2.me/theorems/cd7e75db-6f95-59f2-af4b-ad51fefa6e26
-- title:
--   Claim 8.1 (p. 31): heavy-variable bounds transfer to ε-deviations (corrected: η nondecreasing in δ)
-- statement:
--   There are absolute $C_1,C_2>0$ such that for every function $\eta(d,t,\delta)$ nondecreasing in $\delta$: if every $t$-parallel $d$-round algorithm ($t,d\ge1$) has a coordinate with $\mathbb E_x[W_i(x)]\ge\eta(d,t,\delta)$, $\delta=\min\{\Pr[\mathrm{Acc}_f],\Pr[\mathrm{Rej}_f]\}$, then for every $\varepsilon>0$ every such algorithm has a coordinate with
--   $$\mathbb E_x[W_i(x)]\ge\frac{\varepsilon^2}{C_2}\,\eta\big(d,\lceil C_1/\varepsilon^2\rceil t,\min\{\delta'/2,\varepsilon/2\}\big),\qquad\delta'=\Pr_x[|f(x)-\mathbb Ef|>\varepsilon].$$
--
--   Differences from the source:
--   - correction: η(d, t, δ) an arbitrary function → η(d, t, ·) nondecreasing in δ; reason: the proof (p. 32) only knows min{Pr Acc_F, Pr Rej_F} ≥ min{ε/2, δ/2} for the amplified algorithm and concludes E[W] ≥ η(d, kt, min{ε/2, δ/2}), which needs monotonicity; without it the claim fails: for fixed N, δ takes only the values k/2^N, so η may be 0 there and huge at the non-dyadic point min{ε/2, δ′/2} (ε irrational), where the conclusion becomes false
--   - reading: Ω(ε²), O(t/ε²) → explicit absolute constants, quantified before N, t, d and the algorithm; reason: convention R1: O, Ω, poly stand for absolute constants
--   - encoding: every t-parallel d-round algorithm → t, d ≥ 1 in the hypothesis and the conclusion; reason: at t = 0 there are algorithms on N = 0 bits with no coordinate, which would make the hypothesis unsatisfiable
--   - encoding: |0⟩, unitaries U_r, measurement operator M_0 (Definition 5.3) → ParallelQueryAlg: a starting unit vector init, linear isometry equivalences U, a linear contraction M0 on (ℂ^{[N]}⊗ℂ²)^{⊗t}⊗ℂ^{anc}; indices Fin N; rounds 1-based; reason: U_1|0⟩ ranges over all unit vectors, and a measurement operator is exactly a contraction, so the class of algorithms and their states, weights and acceptance probabilities are the same
-- source:
--   arXiv:2608.19158v1, Claim 8.1, p. 31

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel

set_option autoImplicit false

namespace QSpeedupDepth

/-- **Claim 8.1** (bounding small deviations; arXiv:2608.19158v1, p. 31; corrected). If, for a
function `η(d, t, δ)` nondecreasing in `δ`, every `t`-parallel `d`-round algorithm has a coordinate
with `E_x[W_i(x)] ≥ η(d, t, δ)`, `δ = min{Pr[Acc_f], Pr[Rej_f]}`, then for every `ε > 0` every such
algorithm has a coordinate with
`E_x[W_i(x)] ≥ (ε²/C₂) · η(d, ⌈C₁/ε²⌉ t, min{δ'/2, ε/2})`, `δ' = Pr_x[|f(x) − E f| > ε]`. -/
theorem claim_8_1 : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ η : ℕ → ℕ → ℝ → ℝ, (∀ d t, Monotone (η d t)) →
    (∀ (N t d : ℕ), 1 ≤ t → 1 ≤ d → ∀ A : ParallelQueryAlg N t d, ∃ i : Fin N, η d t A.deltaAR ≤ A.EW i) →
    ∀ ε : ℝ, 0 < ε → ∀ (N t d : ℕ), 1 ≤ t → 1 ≤ d → ∀ A : ParallelQueryAlg N t d, ∃ i : Fin N,
      ε ^ 2 / C₂ * η d (⌈C₁ / ε ^ 2⌉₊ * t) (min (A.devProbGt ε / 2) (ε / 2)) ≤ A.EW i := by sorry

end QSpeedupDepth
