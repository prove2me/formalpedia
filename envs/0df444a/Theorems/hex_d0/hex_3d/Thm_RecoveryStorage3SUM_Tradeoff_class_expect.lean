-- Prove2me | Theorems.hex_d0.hex_3d.Thm_RecoveryStorage3SUM_Tradeoff_class_expect
-- name    : RecoveryStorage3SUM.Tradeoff.class_expect
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:21:57.608052+00:00
-- url     : https://prove2.me/theorems/d03d6637-18ea-5bfb-910e-292417dde60f
-- title:
--   Lemma 4.6: expected other-sum part of $|M_r|$ is $O(n^\delta/\log^2 n)$
-- statement:
--   Expectation step in the proof of Lemma 4.6 (class size bound), p.12.
--
--   Fix a target $c$ and a run with random prime $p$. Let $U$ be the set of unmarked values $s\ne c$, let $w_s=\mathrm{count}(s)\ge0$, and let $E_s$ be the measurable event $s\equiv c\pmod p$. The number of pairs of $M_r$ whose sum is not $c$ is
--
--   $$Y=\sum_{s\in U}w_s\,\mathbf 1_{E_s}.$$
--
--   Suppose $n>1$, $\kappa\ge0$, $\sum_{s\in U}w_s\le n^2$, and $\Pr[E_s]\le\kappa/(n^{2-\delta}\log^2 n)$ for every $s\in U$ (Lemma 2.2). Then
--
--   $$\mathbb E[Y]\le\frac{\kappa\,n^{\delta}}{\log^2 n}.$$
--
--   Combined with Markov's inequality, this shows that $Y$ exceeds $n^{\delta}\log^2 n$ with probability $O(1/\log^4 n)$.
--
--   **Formalization Note** The expectation is the Bochner integral of the finite weighted sum of indicator functions.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, proof of Lemma 4.6 (expected contribution of unmarked s ≠ c), pp.12

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

open MeasureTheory

/-- Proof of Lemma 4.6, p.12: an unmarked value `s ≠ c` contributes `count(s)` pairs to `M_r` only
on the event `s ≡ c (mod p)`, of probability `O(1/(n^{2-δ} log² n))` (Lemma 2.2); since
`∑_s count(s) ≤ n²`, the expected contribution is `O(n^δ / log² n)`. -/
theorem class_expect {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Finset ℤ) (w : ℤ → ℝ) (E : ℤ → Set Ω) (hEm : ∀ s, MeasurableSet (E s))
    (n δ κ : ℝ) (hn : 1 < n) (hw : ∀ s ∈ U, 0 ≤ w s) (hsum : ∑ s ∈ U, w s ≤ n ^ 2) (hκ : 0 ≤ κ)
    (hE : ∀ s ∈ U, μ.real (E s) ≤ κ / (n ^ (2 - δ) * Real.log n ^ 2)) :
    ∫ ω, ∑ s ∈ U, w s * (E s).indicator (fun _ => (1 : ℝ)) ω ∂μ ≤ κ * n ^ δ / Real.log n ^ 2 := by sorry

end RecoveryStorage3SUM.Tradeoff
