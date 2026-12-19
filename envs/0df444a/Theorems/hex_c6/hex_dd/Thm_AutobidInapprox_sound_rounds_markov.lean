-- Prove2me | Theorems.hex_c6.hex_dd.Thm_AutobidInapprox_sound_rounds_markov
-- name    : AutobidInapprox.sound_rounds_markov
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:01:33.873766+00:00
-- url     : https://prove2.me/theorems/c6dd90b1-6512-5e5c-baab-14e82d156c34
-- title:
--   Counting step of Lemma 4.3: at least $T(\lambda-2)/\lambda$ sound rounds
-- statement:
--   This is the counting step at the end of the proof of [Lemma 4.3](p2m:theorem/ef8b9815-6f21-53e7-a8bb-650677045c3c) (Section A.3). After combining the RoS constraints into the average bound (15), the paper concludes that most rounds are *sound*.
--
--   Let $T\ge1$ and let $\bar m^{(1)},\dots,\bar m^{(T)}$ be reals with $\bar m^{(t)}\ge1$ for every round $t\in[T]$ (in the paper, the second-highest multiplier of the label assignment gadget). Suppose that for some $A>0$
--
--   $$\frac1T\sum_{t=1}^T\bar m^{(t)}\ \le\ 1+2A.$$
--
--   Then for every $\lambda>0$, the set $\mathcal T_{\mathrm{sound}}=\{t\in[T]:\bar m^{(t)}\le\lambda A+1\}$ satisfies
--
--   $$|\mathcal T_{\mathrm{sound}}|\ \ge\ T\,\frac{\lambda-2}{\lambda}.$$
--
--   In Lemma 4.3, $A=M|\Sigma|/K$, so $\mathcal T_{\mathrm{sound}}$ is the set of rounds with $\bar m^{(t)}\le\lambda M|\Sigma|/K+1$. This is a Markov-type inequality for the excesses $\bar m^{(t)}-1\ge0$. It is the companion of [the all-rounds version](p2m:theorem/e3c76a4c-bddd-53f4-8c1b-c8cf8887bfff), which takes $K$ large enough that every round is sound.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section A.3 (p. 32), proof of Lemma 4.3: from the average bound (15) to |T_sound,i| >= T(lambda-2)/lambda

import Mathlib
noncomputable section
open Classical

namespace AutobidInapprox
/-- **Counting step of Lemma 4.3** (arXiv:2602.09110v1, p. 32, end of the proof of Lemma 4.3). If
the second highest multipliers `m^{(t)} ≥ 1` satisfy the average bound (15),
`(1/T) Σ_t m^{(t)} ≤ 1 + 2A` with `A > 0`, then for every `λ > 0` the set of rounds with
`m^{(t)} ≤ λA + 1` has at least `T(λ - 2)/λ` elements. -/
theorem sound_rounds_markov (T : ℕ) (hT : 1 ≤ T) (m : ℕ → ℝ) (A lam : ℝ) (hA : 0 < A)
    (hlam : 0 < lam) (h1 : ∀ t ∈ Finset.Icc 1 T, 1 ≤ m t)
    (havg : (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, m t ≤ 1 + 2 * A) :
    (T : ℝ) * (lam - 2) / lam ≤
      (((Finset.Icc 1 T).filter (fun t => m t ≤ lam * A + 1)).card : ℝ) := by
  sorry
end AutobidInapprox
