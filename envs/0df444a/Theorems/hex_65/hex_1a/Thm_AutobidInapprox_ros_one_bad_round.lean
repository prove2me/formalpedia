-- Prove2me | Theorems.hex_65.hex_1a.Thm_AutobidInapprox_ros_one_bad_round
-- name    : AutobidInapprox.ros_one_bad_round
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:05:45.61466+00:00
-- url     : https://prove2.me/theorems/651a787e-49ab-5a42-9314-facda881b9cf
-- title:
--   Time-average RoS with a single bad round (final step of Lemma 4.8)
-- statement:
--   This is the final step in the proof of [Lemma 4.8](p2m:theorem/09a44dfb-fe51-5d8f-98c9-6a3b6495b41e) (Section A.3), which shows that the update rule $m_i^{(t+1)}=\psi_i(r_i^{(t)})$ satisfies the time-average RoS constraint with an $O_T(1/T)$ additive slack.
--
--   Write $g(\tau)=\sum_{j}\bigl(x^{(\tau)}_{ij}v_{ij}-x^{(\tau)}_{ij}p^{(\tau)}_j\bigr)$ for the RoS surplus of autobidder $i$ in round $\tau$. Let $t'$ be the earliest time after which $m_i^{(\tau)}=m_{\mathrm{safe}}$. The proof establishes two facts:
--
--   1. the surplus accumulated over rounds $1,\dots,t'-2$ is nonnegative;
--   2. every round $\tau\ge t'$ has nonnegative surplus.
--
--   This lemma records the conclusion drawn from them. Let $T\ge1$ and $2\le t'\le T+1$, and let $g:\mathbb N\to\mathbb R$ satisfy facts 1 and 2 on $[T]$. Then
--
--   $$\sum_{\tau=1}^{T}g(\tau)\ \ge\ g(t'-1).$$
--
--   Consequently, if the single round $t'-1$ loses at most $C$, that is $g(t'-1)\ge-C$, then
--
--   $$\frac1T\sum_{\tau=1}^Tg(\tau)\ \ge\ -\frac CT,$$
--
--   the time-average RoS constraint with additive slack $C/T=O_T(1/T)$.
--
--   **Formalization Note** The case $t'\in\{1,2\}$, which the paper calls trivial, is the instance $t'=2$ with an empty prefix.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section A.3 (p. 33), proof of Lemma 4.8: last display, (1/T) sum_t sum_j (x v - x p) >= (1/T) sum_j (x^{(t'-1)} v - x^{(t'-1)} p)

import Mathlib
noncomputable section
open Classical

namespace AutobidInapprox
/-- **Final step of the proof of Lemma 4.8** (arXiv:2602.09110v1, p. 33). Let `g τ` be the RoS
surplus `Σ_j (x_{ij}^{(τ)} v_{ij} - x_{ij}^{(τ)} p_j^{(τ)})` of autobidder `i` in round `τ`. If the
surplus accumulated over rounds `1, …, t' - 2` is nonnegative and the surplus of every round
`τ ≥ t'` is nonnegative, then the total surplus over `[T]` is at least that of the single round
`t' - 1`; if that round loses at most `C`, the time-average RoS constraint holds with additive
slack `C / T`. -/
theorem ros_one_bad_round (T t' : ℕ) (hT : 1 ≤ T) (ht' : 2 ≤ t') (htT : t' ≤ T + 1)
    (g : ℕ → ℝ) (C : ℝ)
    (hpre : 0 ≤ ∑ τ ∈ Finset.Icc 1 (t' - 2), g τ)
    (hpost : ∀ τ ∈ Finset.Icc t' T, 0 ≤ g τ) (hC : -C ≤ g (t' - 1)) :
    g (t' - 1) ≤ ∑ τ ∈ Finset.Icc 1 T, g τ ∧
      -C / T ≤ (1 / (T : ℝ)) * ∑ τ ∈ Finset.Icc 1 T, g τ := by
  sorry
end AutobidInapprox
