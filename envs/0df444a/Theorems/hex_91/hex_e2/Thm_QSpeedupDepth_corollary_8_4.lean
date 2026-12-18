-- Prove2me | Theorems.hex_91.hex_e2.Thm_QSpeedupDepth_corollary_8_4
-- name    : QSpeedupDepth.corollary_8_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:13.01115+00:00
-- url     : https://prove2.me/theorems/91e28d37-ec0f-53d3-9e21-94c224a119d4
-- title:
--   Corollary 8.4 (p. 33): N-dependent ε-version of Theorem 7 (corrected: 1 + log N, 1 + log(1/δ))
-- statement:
--   There is an absolute $C>0$ such that for all $N$, $t,d\ge1$, every $t$-parallel $d$-round algorithm, $\varepsilon>0$ and $\delta\in(0,1]$: if $A$ is $\eta$-regular with $\eta\le2^{-Cd^2}\big(t(1+\ln N)/\varepsilon\big)^{-Cd}(1+\ln(1/\delta))^{-1}$, then $\Pr_x[|f(x)-\mathbb Ef|\ge\varepsilon]\le\delta$.
--
--   Differences from the source:
--   - correction: log(1/δ) / ln(N/δ) / log N inside the bound → 1 + log(·) (natural log); reason: the printed form is false at the boundary: at N = 1 (log N = 0) the printed threshold is infinite, and the x_1 algorithm (the 1-query algorithm on N = 1 bit with U_1|0⟩ = |1⟩|−⟩ and M_0 = |1,+⟩⟨1,+| computes f(x) = x_1 exactly, with W_1 ≡ 1 and Pr[Acc] = Pr[Rej] = 1/2) with ε = 1/2 has Pr[|f − E f| ≥ 1/2] = 1 > δ for δ < 1; for δ ≤ 1/2 and N ≥ 2 the two forms agree up to the absolute constants
--   - reading: 2^{−Ω(d²)}, (·)^{−Ω(d)} → explicit absolute constants, quantified before N, t, d and the algorithm; reason: convention R1: O, Ω, poly stand for absolute constants
--   - encoding: δ > 0 → 0 < δ ≤ 1; reason: for δ ≥ 1 the conclusion is trivial (a probability ≤ 1, or a guarantee on a fraction 1 − δ ≤ 0) and log(1/δ) turns negative
--   - encoding: t, d (implicitly ≥ 1) → hypotheses 1 ≤ t, 1 ≤ d; reason: standing assumption of the paper (t queries per round, d rounds); excludes only degenerate algorithms that make no query
--   - encoding: |0⟩, unitaries U_r, measurement operator M_0 (Definition 5.3) → ParallelQueryAlg: a starting unit vector init, linear isometry equivalences U, a linear contraction M0 on (ℂ^{[N]}⊗ℂ²)^{⊗t}⊗ℂ^{anc}; indices Fin N; rounds 1-based; reason: U_1|0⟩ ranges over all unit vectors, and a measurement operator is exactly a contraction, so the class of algorithms and their states, weights and acceptance probabilities are the same
-- source:
--   arXiv:2608.19158v1, Corollary 8.4, p. 33

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel

set_option autoImplicit false

namespace QSpeedupDepth

/-- **Corollary 8.4** (consequence of Theorem 7 and Claim 8.1; arXiv:2608.19158v1, p. 33). If a
`t`-parallel `d`-round algorithm is `η`-regular with
`η ≤ 2^{−C d²} · (t (1 + ln N)/ε)^{−C d} · (1 + ln(1/δ))^{−1}` then `Pr[|f(x) − E f| ≥ ε] ≤ δ`. -/
theorem corollary_8_4 : ∃ C : ℝ, 0 < C ∧ ∀ (N t d : ℕ), 1 ≤ t → 1 ≤ d →
    ∀ (A : ParallelQueryAlg N t d) (ε δ : ℝ), 0 < ε → 0 < δ → δ ≤ 1 → ∀ η : ℝ, A.IsRegular η →
      η ≤ (2 : ℝ) ^ (-(C * (d : ℝ) ^ 2)) * ((t : ℝ) * (1 + Real.log N) / ε) ^ (-(C * d)) *
        (1 + Real.log (1 / δ))⁻¹ →
      A.devProb ε ≤ δ := by sorry

end QSpeedupDepth
