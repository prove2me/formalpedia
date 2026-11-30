-- Prove2me | Theorems.hex_b2.hex_32.Thm_MultiAccessLogspace_Halting_lemma_3_4_symmetry
-- name    : MultiAccessLogspace.Halting.lemma_3_4_symmetry
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:24:37.699931+00:00
-- url     : https://prove2.me/theorems/b232bda7-4ef9-51c1-ad3d-847501e6dd91
-- title:
--   $\Pr[H\notin[k]]=2^{-k}=\Pr[H=k]$
-- statement:
--   This is the symmetry used in the proof of Lemma 3.4 (generating hyporulers).
--
--   Let $H$ be a random variable with values in $\mathbb N\cup\{\infty\}$ such that $\Pr[H=h]=2^{-h}$ for every $h\in[d]=\{1,\dots,d\}$, and let $1\le k\le d$. Then
--
--   $$
--   \Pr\bigl[H\notin[k]\bigr]=1-\sum_{h=1}^{k}2^{-h}=2^{-k}=\Pr[H=k].
--   $$
--
--   In the source, $k=h_j$ is the value of $H_j$. For each earlier index $i<j$, the events "$H_i=h_j$" (another occurrence of the same value) and "$H_i\notin[h_j]$" (a value that ends the scan) have equal probability. Hence $b-1$ occurrences of the first event before any occurrence of the second happen with probability at most $2^{-(b-1)}$.
--
--   **Formalization Note** $H\notin[k]$ is written as $H\ne h$ for all $1\le h\le k$; $H$ is $\mathbb N_\infty$-valued as in the platform statement of Lemma 3.4, and only the masses on $[d]$ are assumed.
-- source:
--   Hoza, Multi-Access Randomness Saves Space, Even for Halting Algorithms (STOC 2027 submission #92), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/92.pdf, Section 3.1, proof of Lemma 3.4 (PDF p. 6): "For each i < j, we have Pr[H_i ∉ [h_j]] = 1 − Σ_{h=1}^{h_j} 2^{−h} = 2^{−h_j} = Pr[H_i = h_j]"

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MultiAccessLogspace.Halting

theorem lemma_3_4_symmetry {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Ω → ℕ∞) (hH : Measurable H) (d : ℕ)
    (hmass : ∀ h : ℕ, 1 ≤ h → h ≤ d → P {ω | H ω = (h : ℕ∞)} = (2 : ℝ≥0∞)⁻¹ ^ h)
    (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    P {ω | ∀ h : ℕ, 1 ≤ h → h ≤ k → H ω ≠ (h : ℕ∞)} = (2 : ℝ≥0∞)⁻¹ ^ k ∧
      P {ω | ∀ h : ℕ, 1 ≤ h → h ≤ k → H ω ≠ (h : ℕ∞)} = P {ω | H ω = (k : ℕ∞)} := by sorry

end MultiAccessLogspace.Halting
