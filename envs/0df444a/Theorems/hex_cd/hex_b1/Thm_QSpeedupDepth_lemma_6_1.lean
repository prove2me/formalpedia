-- Prove2me | Theorems.hex_cd.hex_b1.Thm_QSpeedupDepth_lemma_6_1
-- name    : QSpeedupDepth.lemma_6_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:20.956135+00:00
-- url     : https://prove2.me/theorems/cdb17c64-6d7b-5ed2-8c0d-8ac79fb73aea
-- title:
--   Lemma 6.1 (p. 19): N-dependent warm-up, η ≤ (dt ln(N/δ))^{−Ω(2^d)} implies min{Pr Acc, Pr Rej} ≤ δ (corrected: 1 + ln(N/δ))
-- statement:
--   There is an absolute $C>0$ such that for all $N$, $t,d\ge1$, every $t$-parallel $d$-round algorithm and $\delta\in(0,1]$: if $A$ is $\eta$-regular with $\eta\le\big(dt(1+\ln(N/\delta))\big)^{-C2^d}$ then $\min\{\Pr[\mathrm{Acc}_f],\Pr[\mathrm{Rej}_f]\}\le\delta$.
--
--   Differences from the source:
--   - correction: log(1/δ) / ln(N/δ) / log N inside the bound → 1 + log(·) (natural log); reason: the printed form is false at the boundary: the x_1 algorithm (the 1-query algorithm on N = 1 bit with U_1|0⟩ = |1⟩|−⟩ and M_0 = |1,+⟩⟨1,+| computes f(x) = x_1 exactly, with W_1 ≡ 1 and Pr[Acc] = Pr[Rej] = 1/2) with δ ∈ (1/e, 1/2): ln(N/δ) < 1, so the printed threshold exceeds 1 = E[W_1] for every constant, while min{Pr Acc, Pr Rej} = 1/2 > δ; for δ ≤ 1/2 and N ≥ 2 the two forms agree up to the absolute constants
--   - reading: −Ω(2^d) → explicit absolute constants, quantified before N, t, d and the algorithm; reason: convention R1: O, Ω, poly stand for absolute constants
--   - encoding: δ > 0 → 0 < δ ≤ 1; reason: for δ ≥ 1 the conclusion is trivial (a probability ≤ 1, or a guarantee on a fraction 1 − δ ≤ 0) and log(1/δ) turns negative
--   - encoding: t, d (implicitly ≥ 1) → hypotheses 1 ≤ t, 1 ≤ d; reason: standing assumption of the paper (t queries per round, d rounds); excludes only degenerate algorithms that make no query
--   - encoding: |0⟩, unitaries U_r, measurement operator M_0 (Definition 5.3) → ParallelQueryAlg: a starting unit vector init, linear isometry equivalences U, a linear contraction M0 on (ℂ^{[N]}⊗ℂ²)^{⊗t}⊗ℂ^{anc}; indices Fin N; rounds 1-based; reason: U_1|0⟩ ranges over all unit vectors, and a measurement operator is exactly a contraction, so the class of algorithms and their states, weights and acceptance probabilities are the same
-- source:
--   arXiv:2608.19158v1, Lemma 6.1, p. 19

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel

set_option autoImplicit false

namespace QSpeedupDepth

/-- **Lemma 6.1** (Lemma 4.3 with a dependence on `N`; arXiv:2608.19158v1, p. 19). If a `t`-parallel
`d`-round algorithm is `η`-regular with `η ≤ (d t (1 + ln(N/δ)))^{−C 2^d}` then
`min{Pr[Acc_f], Pr[Rej_f]} ≤ δ` (`C` absolute, `δ ∈ (0, 1]`). -/
theorem lemma_6_1 : ∃ C : ℝ, 0 < C ∧ ∀ (N t d : ℕ), 1 ≤ t → 1 ≤ d →
    ∀ (A : ParallelQueryAlg N t d) (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ η : ℝ, A.IsRegular η →
      η ≤ ((d : ℝ) * t * (1 + Real.log (N / δ))) ^ (-(C * 2 ^ d)) → A.deltaAR ≤ δ := by sorry

end QSpeedupDepth
