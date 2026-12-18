-- Prove2me | Theorems.hex_b4.hex_65.Thm_QSpeedupDepth_lemma_7_4
-- name    : QSpeedupDepth.lemma_7_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:12.19343+00:00
-- url     : https://prove2.me/theorems/b4658c51-dab4-576a-8f3f-269bef27843c
-- title:
--   Lemma 7.4 (p. 25): good inputs are biased, Σ(d−r+1)²γ_r ≤ c implies Pr[Acc]·Pr[Rej ∩ Good(≤d)] ≤ exp(−Ω(m_d/(t d³)))
-- statement:
--   There are absolute $c,c'>0$ such that for every $t$-parallel $d$-round algorithm, parameters $m_1\ge\dots\ge m_d$ in $[N]$ and reals $\gamma_r$: if $\sum_{r\in[d]}(d-r+1)^2\gamma_r\le c$ then $\Pr[\mathrm{Acc}]\cdot\Pr[\mathrm{Rej}\cap\mathrm{Good}(\le d)]\le\exp(-c'm_d/(td^3))$.
--
--   Differences from the source:
--   - reading: Ω(·) in the exponent → explicit absolute constants, quantified before N, t, d and the algorithm; reason: convention R1: O, Ω, poly stand for absolute constants
--   - generalization: γ_1 ≤ ⋯ ≤ γ_d in [0, 1] → arbitrary real γ; reason: not used by the proof; the source's parameters are a special case
--   - encoding: |0⟩, unitaries U_r, measurement operator M_0 (Definition 5.3) → ParallelQueryAlg: a starting unit vector init, linear isometry equivalences U, a linear contraction M0 on (ℂ^{[N]}⊗ℂ²)^{⊗t}⊗ℂ^{anc}; indices Fin N; rounds 1-based; reason: U_1|0⟩ ranges over all unit vectors, and a measurement operator is exactly a contraction, so the class of algorithms and their states, weights and acceptance probabilities are the same
-- source:
--   arXiv:2608.19158v1, Lemma 7.4, p. 25

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_5c.hex_0e.Def_QSpeedupDepth_Distances

set_option autoImplicit false

namespace QSpeedupDepth

/-- **Lemma 7.4** (good inputs are biased; arXiv:2608.19158v1, p. 25). There are absolute `c, c' > 0`
such that, for antitone `m_1 ≥ ⋯ ≥ m_d` in `[N]`, if `Σ_{r ∈ [d]} (d − r + 1)² γ_r ≤ c` then
`Pr[Acc] · Pr[Rej ∩ Good(≤ d)] ≤ exp(−c' m_d/(t d³))`. -/
theorem lemma_7_4 : ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ (N t d : ℕ) (A : ParallelQueryAlg N t d)
    (m : ℕ → ℕ) (γ : ℕ → ℝ), (∀ r ∈ Finset.Icc 1 d, 1 ≤ m r ∧ m r ≤ N) →
    (∀ r₁ r₂, 1 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ d → m r₂ ≤ m r₁) →
    ∑ r ∈ Finset.Icc 1 d, ((d : ℝ) - r + 1) ^ 2 * γ r ≤ c →
      prSet A.AccSet * prSet (A.RejSet ∩ A.Good7 m γ d) ≤
        Real.exp (-(c' * m d / (t * (d : ℝ) ^ 3))) := by sorry

end QSpeedupDepth
