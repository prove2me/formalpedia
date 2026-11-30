-- Prove2me | Theorems.hex_98.hex_30.Thm_FoundationsML_ModelSelection_srm_fixed_comparator_failure_pointwise_separable
-- name    : FoundationsML.ModelSelection.srm_fixed_comparator_failure_pointwise_separable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:21:41.600815+00:00
-- url     : https://prove2.me/theorems/98301157-660e-453c-8ea8-097ee724fb98
-- title:
--   SRM bound against a fixed comparator: failure probability $\le 3e^{-m\varepsilon^2/2}$
-- statement:
--   The SRM bound against a fixed comparison hypothesis, the core of the proof of Theorem 4.2.
--
--   Let $D$ be a probability distribution on a measurable space $X$, let $c:X\to\{-1,+1\}$ be a measurable target, and let $(H_k)_{k\ge1}$ be pointwise-separable sets of measurable $\{-1,+1\}$-valued hypotheses. Let $m\ge1$, let $k(h)$ be the least index with $h\in H_k$, and let $h_S^{SRM}\in\bigcup_kH_k$ minimize the penalized empirical error
--   $$F_k(h)=\widehat R_S(h)+\mathfrak R_m(H_k)+\sqrt{\log k/m}$$
--   over all $k\ge1$ and $h\in H_k$, with its own value computed at $k(h_S^{SRM})$. Then for every fixed $h\in\bigcup_{k\ge1}H_k$ and every $\varepsilon>0$,
--   $$\Pr_{S\sim D^m}\Big[R(h_S^{SRM})>R(h)+2\,\mathfrak R_m(H_{k(h)})+\sqrt{\frac{\log k(h)}{m}}+\varepsilon\Big]\le3\,e^{-m\varepsilon^2/2}.$$
--
--   In the proof of Theorem 4.2 the failure probability splits as $2e^{-m\varepsilon^2/2}$ for some class violating its penalized deviation bound (Eq. 4.5) plus $e^{-m\varepsilon^2/2}$ for the empirical error of the fixed $h$ exceeding its risk by $\varepsilon/2$. Outside both events the argmin property of $h_S^{SRM}$ gives the inequality deterministically. Passing to the infimum over $h$ (`measure_gt_sInf_le`) and setting $3e^{-m\varepsilon^2/2}=\delta$ (`srm_confidence_calibration`) then yields the theorem.
--
--   **Formalization Note.** The probability is the outer measure of the event, since $h_S^{SRM}$ is an arbitrary selection and need not be measurable in $S$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, proof of Theorem 4.2, p. 67 (Eq. 4.5 and the comparison with a fixed h)

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- The fixed-comparator bound in the proof of Theorem 4.2 (SRM; Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, p. 67), before passing to the infimum: for
pointwise-separable classes and any fixed `h` in the union,
`P[R(h_SRM) > R(h) + 2 R_m(H_{k(h)}) + sqrt(log k(h)/m) + ε] ≤ 3 exp(-m ε²/2)`. -/
theorem srm_fixed_comparator_failure_pointwise_separable {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1)
    (hc_meas : Measurable c) (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHk_meas : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (m : ℕ) (hm : 0 < m)
    (hsep : ∀ k, 1 ≤ k → ∃ H0 : Set (X → ℝ), H0.Countable ∧ H0 ⊆ Hk k ∧
      ∀ h ∈ Hk k, ∃ q : ℕ → (X → ℝ), (∀ n, q n ∈ H0) ∧
        ∀ x, Filter.Tendsto (fun n => q n x) Filter.atTop (nhds (h x)))
    (hSRM : (Fin m → X) → (X → ℝ))
    (hSRM_mem : ∀ S, ∃ k, 1 ≤ k ∧ hSRM S ∈ Hk k)
    (hSRM_min : ∀ S, ∀ k, 1 ≤ k → ∀ h ∈ Hk k,
      EmpiricalError S c (hSRM S) + RademacherComplexity D (Hk (LeastIndex Hk (hSRM S))) m +
          Real.sqrt (Real.log (LeastIndex Hk (hSRM S)) / m) ≤
        EmpiricalError S c h + RademacherComplexity D (Hk k) m + Real.sqrt (Real.log k / m))
    (h : X → ℝ) (hh : h ∈ ⋃ k ≥ 1, Hk k) (ε : ℝ) (hε : 0 < ε) :
    Measure.pi (fun _ : Fin m => D) {S : Fin m → X |
        GeneralizationError D c h + 2 * RademacherComplexity D (Hk (LeastIndex Hk h)) m +
          Real.sqrt (Real.log (LeastIndex Hk h) / m) + ε < GeneralizationError D c (hSRM S)} ≤
      ENNReal.ofReal (3 * Real.exp (-((m : ℝ) * ε ^ 2 / 2))) := by sorry

end FoundationsML.ModelSelection
