-- Prove2me | Theorems.hex_c5.hex_e9.Thm_RecoveryStorage3SUM_Tradeoff_recover_both_events
-- name    : RecoveryStorage3SUM.Tradeoff.recover_both_events
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:22:18.694177+00:00
-- url     : https://prove2.me/theorems/c5e9e2de-a0ca-51e1-a379-23f2057026ef
-- title:
--   Lemma 4.10: both good events hold w.p. $\ge 1-(C/\log n+n^{-d})$
-- statement:
--   Both good events of Lemma 4.10 hold together, from the proof of Lemma 4.10, Section 4.3, p.13.
--
--   Let $(\Omega,\mu)$ be a probability space and let $\mathrm{Big},\mathrm{Miss}\subseteq\Omega$ be measurable events. Suppose
--
--   1. $\mu(\mathrm{Big})\le C/\log n$, and
--   2. $\mu(\mathrm{Miss}\setminus\mathrm{Big})\le n^{-d}$.
--
--   Then
--
--   $$\mu\bigl(\mathrm{Big}^{c}\cap\mathrm{Miss}^{c}\bigr)\ge1-\Bigl(\frac{C}{\log n}+n^{-d}\Bigr).$$
--
--   In Lemma 4.10, $\mathrm{Big}$ is the event $|M_r|>2n^\delta\log^2n$, which has probability $O(1/\log n)$ by Lemma 4.6. $\mathrm{Miss}$ is the event that some first coordinate occurring in $M_r$ does not enter $\widehat A$. Lemma 4.7 bounds it by $n^{-d}$ when $|M_r|\le2n^\delta\log^2n$, which is hypothesis 2. The conclusion is the sentence 'Assume both events hold which occur with probability $1-O(1/\log n)$'.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.3, proof of Lemma 4.10 ('By Lemma 4.6 we have |M_r| <= 2n^delta log^2 n except with probability O(1/log n), and given that, by Lemma 4.7, w.h.p. every first coordinate occurring in M_r enters A^. Assume both events hold which occur with probability 1-O(1/log n)'), p.13

import Mathlib
open MeasureTheory

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Lemma 4.10, p.13: if the event `Big` (`|M_r| > 2 n^δ log² n`) has probability at
most `C / log n` (Lemma 4.6), and the event `Miss` (some first coordinate of `M_r` does not
enter `Â`) has probability at most `n^{-d}` outside `Big` (Lemma 4.7, conditioned on the size
bound), then both good events hold with probability at least `1 - (C / log n + n^{-d})`. -/
theorem recover_both_events {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Big Miss : Set Ω) (hB : MeasurableSet Big)
    (hM : MeasurableSet Miss) (n C d : ℝ) (h1 : μ.real Big ≤ C / Real.log n)
    (h2 : μ.real (Miss \ Big) ≤ n ^ (-d)) :
    1 - (C / Real.log n + n ^ (-d)) ≤ μ.real (Bigᶜ ∩ Missᶜ) := by sorry

end RecoveryStorage3SUM.Tradeoff
