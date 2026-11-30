-- Prove2me | Theorems.hex_5f.hex_f4.Thm_OnlineRealSampling_Exact_Aux_coin_cylinder
-- name    : OnlineRealSampling.Exact.Aux.coin_cylinder
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:16:53.657472+00:00
-- url     : https://prove2.me/theorems/5ff4ef06-833e-59fe-9da7-3eb49d013a43
-- title:
--   Cylinder probability of fair bits
-- statement:
--   Let $B_1,B_2,\dots$ be i.i.d. fair bits, stored as $\omega:\mathbb N\to\{0,1\}$. For every fixed sequence $\omega$ and every $n\in\mathbb N$, the event that the first $n$ bits agree with those of $\omega$ has probability
--
--   $$\Pr\big[\omega'_j=\omega_j\ (j<n)\big]=2^{-n}.$$
--
--   **Formalization Note** Machines, oracles, fair bits and Algorithm 2 are those of the mission's definition files (`Def_OnlineRealSampling_Exact_*`).
-- source:
--   Draper–Harris–Saad, Online Random Sampling with Real Probabilities, STOC 2027 submission #103, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/103.pdf, Section 3 (fair coin flips)

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online

open MeasureTheory
open scoped ENNReal

namespace OnlineRealSampling.Exact.Aux


/-- A cylinder fixing the first `n` fair bits has probability `2^{-n}`. -/
theorem coin_cylinder (ω : ℕ → Bool) (n : ℕ) :
    coinMeasure {ω' | ∀ j, j < n → ω' j = ω j} = (1 / 2 : ℝ≥0∞) ^ n := by sorry
end OnlineRealSampling.Exact.Aux
