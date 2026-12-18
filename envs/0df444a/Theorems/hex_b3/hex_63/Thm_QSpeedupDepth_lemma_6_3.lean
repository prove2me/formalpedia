-- Prove2me | Theorems.hex_b3.hex_63.Thm_QSpeedupDepth_lemma_6_3
-- name    : QSpeedupDepth.lemma_6_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:09.795606+00:00
-- url     : https://prove2.me/theorems/b363b98d-82f2-59f4-92ac-0999d095b2dd
-- title:
--   Lemma 6.3 (p. 19): regularity implies few bad inputs, Pr[Bad] ≤ δ (corrected: 1 + ln(N/δ))
-- statement:
--   For every $c>0$ there is $C>0$ such that for all $N$, $t,d\ge1$, every $t$-parallel $d$-round algorithm and $\delta\in(0,1)$: if $A$ is $\eta$-regular with $\eta\le\big(dt(1+\ln(N/\delta))\big)^{-C2^d}$ (Lemma 6.1's hypothesis), then $\Pr[\mathrm{Bad}]\le\delta$, where $\mathrm{Bad}=\{x:\exists r\in[d],i\in[N],\ w_i^{(r)}(x)\ge\gamma^*\}$ and $\gamma^*=c/(d^4t\ln(1/\delta))$.
--
--   Differences from the source:
--   - reading: Bad defined with γ* := O(1/(d⁴ t ln(1/δ))), under Lemma 6.1's hypothesis → for every c > 0 (γ* = c/(d⁴ t ln(1/δ))) some C works in η ≤ (dt(1 + ln(N/δ)))^{−C 2^d}; reason: the lemma inherits Lemma 6.1's hypothesis and Section 6.1's γ*; quantifying every c covers the constant fixed in Lemma 6.2
--   - correction: log(1/δ) / ln(N/δ) / log N inside the bound → 1 + log(·) (natural log); reason: the printed form is false at the boundary: with N = d = t = 1 every weight equals 1 and Bad = {0,1}^N once γ* ≤ 1; for c < 1 and δ ∈ [1/e, e^{−c}] the printed threshold (ln(1/δ))^{−2C} ≥ 1 is met by the 1-bit algorithm (the 1-query algorithm on N = 1 bit with U_1|0⟩ = |1⟩|−⟩ and M_0 = |1,+⟩⟨1,+| computes f(x) = x_1 exactly, with W_1 ≡ 1 and Pr[Acc] = Pr[Rej] = 1/2) while Pr[Bad] = 1 > δ; for δ ≤ 1/2 and N ≥ 2 the two forms agree up to the absolute constants
--   - encoding: δ → δ ∈ (0, 1); reason: γ* is undefined at δ = 1
--   - encoding: t, d (implicitly ≥ 1) → hypotheses 1 ≤ t, 1 ≤ d; reason: standing assumption of the paper (t queries per round, d rounds); excludes only degenerate algorithms that make no query
--   - encoding: |0⟩, unitaries U_r, measurement operator M_0 (Definition 5.3) → ParallelQueryAlg: a starting unit vector init, linear isometry equivalences U, a linear contraction M0 on (ℂ^{[N]}⊗ℂ²)^{⊗t}⊗ℂ^{anc}; indices Fin N; rounds 1-based; reason: U_1|0⟩ ranges over all unit vectors, and a measurement operator is exactly a contraction, so the class of algorithms and their states, weights and acceptance probabilities are the same
-- source:
--   arXiv:2608.19158v1, Lemma 6.3, p. 19

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_5c.hex_0e.Def_QSpeedupDepth_Distances

set_option autoImplicit false

namespace QSpeedupDepth

/-- **Lemma 6.3** (regularity ⇒ few bad inputs; arXiv:2608.19158v1, p. 19). Under Lemma 6.1's
regularity hypothesis `η ≤ (d t (1 + ln(N/δ)))^{−C 2^d}`, `Pr[Bad] ≤ δ`, where
`Bad = {x : ∃ r, i, w_i^{(r)}(x) ≥ γ*}` and `γ* = c/(d⁴ t ln(1/δ))`; for every `c > 0` some absolute
`C` works. -/
theorem lemma_6_3 : ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧ ∀ (N t d : ℕ), 1 ≤ t → 1 ≤ d →
    ∀ (A : ParallelQueryAlg N t d) (δ : ℝ), 0 < δ → δ < 1 → ∀ η : ℝ, A.IsRegular η →
      η ≤ ((d : ℝ) * t * (1 + Real.log (N / δ))) ^ (-(C * 2 ^ d)) →
      prSet (A.BadStar (ParallelQueryAlg.gammaStar c d t δ)) ≤ δ := by sorry

end QSpeedupDepth
