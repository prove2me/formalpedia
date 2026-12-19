-- Prove2me | Theorems.hex_61.hex_47.Thm_AutobidInapprox_lemma43_average_bound
-- name    : AutobidInapprox.lemma43_average_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:39:05.604544+00:00
-- url     : https://prove2.me/theorems/61474619-3d68-5b9d-b399-e34e0d74b0e6
-- title:
--   Inequality (15): average second-highest multiplier in the label gadget
-- statement:
--   This is inequality (15) in the proof of [Lemma 4.3](p2m:theorem/ef8b9815-6f21-53e7-a8bb-650677045c3c) (Section A.3, p. 32). It turns the time-average RoS constraints of the label assignment gadget into a bound on the average second-highest multiplier.
--
--   Let $\sigma=|\Sigma|\ge0$, $K>0$, $T\ge1$. For each round $t\in[T]$ let $V_t$ be the total value obtained by the gadget's autobidders, $P_t$ their total payment, and $\bar m^{(t)}$ the second-highest multiplier. Assume:
--
--   1. the total value per round is at most $M\sigma+K$: $V_t\le M\sigma+K$;
--   2. the winner of item $\sigma+1$ pays at least $K\bar m^{(t)}$: $P_t\ge K\bar m^{(t)}$;
--   3. the $\beta$-approximate time-average RoS constraints of the $\sigma$ autobidders, summed, give $\sum_tP_t\le\sum_tV_t+\sigma\beta T$.
--
--   Then
--
--   $$\frac1T\sum_{t=1}^T\bar m^{(t)}\ \le\ \frac{M\sigma}{K}+1+\frac{\beta\sigma}{K},$$
--
--   and if moreover $\beta\le M$,
--
--   $$\frac1T\sum_{t=1}^T\bar m^{(t)}\ \le\ 1+\frac{2M\sigma}{K}.$$
--
--   Combined with the [counting step](p2m:theorem/c6dd90b1-6512-5e5c-baab-14e82d156c34), this yields Lemma 4.3: at least $T(\lambda-2)/\lambda$ rounds have $\bar m^{(t)}\le\lambda M\sigma/K+1$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section A.3 (p. 32), proof of Lemma 4.3, inequality (15): (1/T) sum_t m^(t) <= M|Sigma|/K + 1 + beta|Sigma|/K <= 1 + 2M|Sigma|/K

import Mathlib
noncomputable section

namespace AutobidInapprox
/-- **Inequality (15) in the proof of Lemma 4.3** (arXiv:2602.09110v1, Section A.3, p. 32). In the label
assignment gadget with alphabet size `σ = |Σ|`, suppose that in every round `t ∈ [T]` the total value
obtained by the autobidders is `V_t ≤ Mσ + K` and the total payment is `P_t ≥ K m̄^{(t)}`, where
`m̄^{(t)}` is the second highest multiplier, and that the `σ` autobidders' `β`-approximate
time-average RoS constraints sum to `Σ_t P_t ≤ Σ_t V_t + σβT`. Then
`(1/T) Σ_t m̄^{(t)} ≤ Mσ/K + 1 + βσ/K`, which is at most `1 + 2Mσ/K` when `β ≤ M`. -/
theorem lemma43_average_bound (T : ℕ) (hT : 1 ≤ T) (σ M K β : ℝ) (hσ : 0 ≤ σ) (hK : 0 < K)
    (V P mbar : ℕ → ℝ)
    (hV : ∀ t ∈ Finset.Icc 1 T, V t ≤ M * σ + K)
    (hP : ∀ t ∈ Finset.Icc 1 T, K * mbar t ≤ P t)
    (hros : ∑ t ∈ Finset.Icc 1 T, P t ≤ ∑ t ∈ Finset.Icc 1 T, V t + σ * β * T) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, mbar t ≤ M * σ / K + 1 + β * σ / K ∧
      (β ≤ M → (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, mbar t ≤ 1 + 2 * M * σ / K) := by
  sorry
end AutobidInapprox
