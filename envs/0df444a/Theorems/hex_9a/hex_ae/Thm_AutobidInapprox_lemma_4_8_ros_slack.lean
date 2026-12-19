-- Prove2me | Theorems.hex_9a.hex_ae.Thm_AutobidInapprox_lemma_4_8_ros_slack
-- name    : AutobidInapprox.lemma_4_8_ros_slack
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T15:43:08.131957+00:00
-- url     : https://prove2.me/theorems/9aaeb22d-c0e9-5a17-a320-acc4cf773378
-- title:
--   Lemma 4.8: time-average RoS with $O(1/T)$ slack
-- statement:
--   This is the final display in the proof of Lemma 4.8 (p. 33), which shows that the update rule satisfies the time-average RoS constraint up to an additive $O_T(1/T)$ slack.
--
--   Fix autobidder $i$ in a second-price sequence over $T$ rounds and write $\sigma_\tau=\sum_j\bigl(x^{(\tau)}_{ij}v_{ij}-x^{(\tau)}_{ij}p^{(\tau)}_j\bigr)$ for its surplus in round $\tau$. Suppose that, for some $t_0$ with $t_0+1\le T$:
--
--   1. the cumulative surplus of the first $t_0$ rounds is nonnegative, $\sum_{\tau\le t_0}\sigma_\tau\ge0$;
--   2. every round after $t_0+1$ has nonnegative surplus, $\sigma_\tau\ge0$ for $t_0+2\le\tau\le T$;
--   3. in round $t_0+1$ all multipliers lie in $[1,M]$ and $x^{(t_0+1)}_{ij}\in[0,1]$.
--
--   Then
--
--   $$
--   \frac1T\sum_{t=1}^{T}\sum_j x^{(t)}_{ij}v_{ij}\;\ge\;\frac1T\sum_{t=1}^{T}\sum_j x^{(t)}_{ij}p^{(t)}_j-\frac{M\sum_{j}\sum_{o}v_{oj}}{T}.
--   $$
--
--   In the paper, $t_0=t'-2$, where $t'$ is the first round after which the multiplier stays at $m_{\mathrm{safe},i}$. Condition 1 is $r^{(t'-2)}_i\ge1$, and condition 2 holds because rounds at the safe multiplier have nonnegative surplus (see `below_dominated_sup_wins_at_one`). The only possibly deficient round is $t'-1$, whose deficit is at most $M\sum_{j,o}v_{oj}$. This yields the slack $\beta=O_T(1/T)$ claimed in Lemma 4.8.
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, proof of Lemma 4.8, p. 33 (PDF p. 36), last display and 'the time-average RoS constraint is satisfied with an O_T(1/T) additive slackness'.

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox
theorem lemma_4_8_ros_slack {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hv : ∀ i j, 0 ≤ I.val i j) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (i : N) (T t₀ : ℕ)
    (hT : t₀ + 1 ≤ T)
    (hpre : 0 ≤ ∑ τ ∈ Finset.Icc 1 t₀, ∑ j, (x τ i j * I.val i j - x τ i j * I.highestOther (m τ) i j))
    (hpost : ∀ τ ∈ Finset.Icc (t₀ + 2) T,
      0 ≤ ∑ j, (x τ i j * I.val i j - x τ i j * I.highestOther (m τ) i j))
    (hm : ∀ o, 1 ≤ m (t₀ + 1) o ∧ m (t₀ + 1) o ≤ I.M) (hx : ∀ j, 0 ≤ x (t₀ + 1) i j ∧ x (t₀ + 1) i j ≤ 1) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j ≥
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j -
        I.M * (∑ j, ∑ o, I.val o j) / T := by
  sorry
end AutobidInapprox
