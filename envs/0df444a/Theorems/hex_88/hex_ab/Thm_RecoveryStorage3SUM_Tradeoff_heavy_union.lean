-- Prove2me | Theorems.hex_88.hex_ab.Thm_RecoveryStorage3SUM_Tradeoff_heavy_union
-- name    : RecoveryStorage3SUM.Tradeoff.heavy_union
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:20:40.726134+00:00
-- url     : https://prove2.me/theorems/88ab3b0e-f62e-50da-806d-a945b2a721e5
-- title:
--   Lemma 4.1: union bound $n^2\cdot n^{-3\log n}=n^{2-3\log n}$ over heavy values
-- statement:
--   Union bound concluding the proof of Lemma 4.1 (heavy coverage), p.10.
--
--   Let $(\Omega,\mu)$ be the probability space of the sample $R$, let $n>0$, and let $H$ be the set of heavy values of $A+B$, so that $|H|\le n^2$. For $c\in H$ let $\mathrm{Miss}_c$ be the event that $c$ is not marked. If every heavy value is missed with probability at most $n^{-3\log n}$ (the estimate $(1-\mathrm{count}(c)/n)^{|R|}\le n^{-3\log n}$), then
--
--   $$\Pr\Bigl[\bigcup_{c\in H}\mathrm{Miss}_c\Bigr]\le n^{2}\cdot n^{-3\log n}=n^{2-3\log n}.$$
--
--   Hence, with high probability over the choice of $R$, every heavy value is marked.
--
--   **Formalization Note** $\log$ is the natural logarithm, powers are real powers, and the probability is `μ.real`.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.1 (final union bound), p.10

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

open MeasureTheory

/-- Proof of Lemma 4.1, p.10: each heavy value is left unmarked with probability at most
`n^{-3 log n}`; a union bound over the at most `n²` values of `A + B` shows that some heavy value
is unmarked with probability at most `n^{2 - 3 log n}`. -/
theorem heavy_union {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Finset ℤ) (Miss : ℤ → Set Ω) (n : ℝ) (hn : 0 < n)
    (hH : (H.card : ℝ) ≤ n ^ 2)
    (hM : ∀ c ∈ H, μ.real (Miss c) ≤ n ^ (-(3 * Real.log n))) :
    μ.real (⋃ c ∈ H, Miss c) ≤ n ^ (2 - 3 * Real.log n) := by sorry

end RecoveryStorage3SUM.Tradeoff
