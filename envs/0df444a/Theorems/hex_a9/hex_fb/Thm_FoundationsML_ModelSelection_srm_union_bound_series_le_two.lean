-- Prove2me | Theorems.hex_a9.hex_fb.Thm_FoundationsML_ModelSelection_srm_union_bound_series_le_two
-- name    : FoundationsML.ModelSelection.srm_union_bound_series_le_two
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:48:36.771053+00:00
-- url     : https://prove2.me/theorems/a9fb5c45-79b6-5b57-acf9-11748a76d000
-- title:
--   (4.5): $\sum_{k\ge1}e^{-2m(\epsilon+\sqrt{\log k/m})^2}\le\frac{\pi^2}6e^{-2m\epsilon^2}\le2e^{-2m\epsilon^2}$
-- statement:
--   The union-bound series (4.5) in the proof of the SRM learning guarantee (Theorem 4.2).
--
--   Let $m\ge1$ be the sample size and $\epsilon\ge0$. Then
--   $$\sum_{k=1}^{\infty}\exp\!\Big(-2m\Big[\epsilon+\sqrt{\tfrac{\log k}{m}}\Big]^2\Big)\le e^{-2m\epsilon^2}\sum_{k=1}^\infty\frac1{k^2}=\frac{\pi^2}{6}\,e^{-2m\epsilon^2}\le2\,e^{-2m\epsilon^2}.$$
--
--   This is the final part of inequality (4.5). After the union bound over the hypothesis sets $H_k$ and the one-sided Rademacher bound for each $H_k$ at confidence level $\epsilon+\sqrt{\log k/m}$, the failure probabilities form this series. It is summed using $e^{-2m(\epsilon+\sqrt{\log k/m})^2}\le e^{-2m\epsilon^2}e^{-2\log k}=e^{-2m\epsilon^2}/k^2$ and Euler's identity $\sum_k1/k^2=\pi^2/6\le2$.
--
--   **Formalization Note.** The series is indexed by $k\in\mathbb N$ with the class index $k+1$, and the sample size is called `n` in Lean.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, proof of Theorem 4.2, p. 66, inequality (4.5) (last three steps)

import Mathlib

open Real

namespace FoundationsML.ModelSelection

/-- The summation step (4.5) in the proof of Theorem 4.2 (SRM; Mohri, Rostamizadeh &
Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, p. 66): for a sample size `m ≥ 1`
(here `n`) and `ε ≥ 0`, `Σ_{k≥1} e^{−2m(ε + √(log k / m))²} ≤ (π²/6) e^{−2mε²} ≤ 2 e^{−2mε²}`. -/
theorem srm_union_bound_series_le_two (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 ≤ ε) :
    ∑' k : ℕ, Real.exp (-(2 * (n : ℝ) * (ε + Real.sqrt (Real.log ((k : ℝ) + 1) / n)) ^ 2)) ≤
        π ^ 2 / 6 * Real.exp (-(2 * (n : ℝ) * ε ^ 2)) ∧
      π ^ 2 / 6 * Real.exp (-(2 * (n : ℝ) * ε ^ 2)) ≤ 2 * Real.exp (-(2 * (n : ℝ) * ε ^ 2)) := by sorry

end FoundationsML.ModelSelection
