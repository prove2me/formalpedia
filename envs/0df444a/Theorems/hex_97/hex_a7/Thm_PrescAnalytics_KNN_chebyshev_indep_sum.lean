-- Prove2me | Theorems.hex_97.hex_a7.Thm_PrescAnalytics_KNN_chebyshev_indep_sum
-- name    : PrescAnalytics.KNN.chebyshev_indep_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:22:57.287309+00:00
-- url     : https://prove2.me/theorems/97a7a781-2a1d-5d27-b00f-777fad7dee22
-- title:
--   Chebyshev's inequality for sums of independent bounded functions of independent random elements
-- statement:
--   Let $S_0,S_1,\dots$ be mutually independent measurable random elements of a measurable space $E$, let $f_i:E\to\mathbb R$ be measurable with $|f_i|\le B$, let $n\in\mathbb N$ and $\varepsilon>0$. Then
--
--   $$P\Big(\Big|\sum_{i<n}\big(f_i(S_i)-E f_i(S_i)\big)\Big|\ge\varepsilon\Big)\le\frac{\sum_{i<n}E\big[f_i(S_i)^2\big]}{\varepsilon^2}.$$
--
--   The variance of the sum is the sum of the variances by independence, and each variance is at most the second moment.
-- source:
--   Standard (Chebyshev inequality and additivity of variance under independence); used in the proof of Walk (2010), Theorem 5

import Mathlib
import Definitions.hex_c0.hex_ca.Def_PrescAnalytics_KNN_Basic

open MeasureTheory ProbabilityTheory Filter Topology
namespace PrescAnalytics.KNN

theorem chebyshev_indep_sum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Type*} [MeasurableSpace E]
    (S : ℕ → Ω → E) (hS_meas : ∀ i, Measurable (S i)) (hS_indep : iIndepFun S P)
    (f : ℕ → E → ℝ) (hf : ∀ i, Measurable (f i)) (B : ℝ) (hB : ∀ i e, |f i e| ≤ B)
    (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    P {ω | ε ≤ |∑ i ∈ Finset.range n, (f i (S i ω) - ∫ ω', f i (S i ω') ∂P)|}
      ≤ ENNReal.ofReal ((∑ i ∈ Finset.range n, ∫ ω', (f i (S i ω')) ^ 2 ∂P) / ε ^ 2) := by sorry

end PrescAnalytics.KNN
