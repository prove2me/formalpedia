-- Prove2me | Theorems.hex_6c.hex_71.Thm_FoundationsML_ModelSelection_srm_learning_guarantee_pointwise_separable_pi_sq
-- name    : FoundationsML.ModelSelection.srm_learning_guarantee_pointwise_separable_pi_sq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:58:13.500892+00:00
-- url     : https://prove2.me/theorems/6c71d1cc-4e3c-540b-b532-56a2a3beb489
-- title:
--   SRM learning guarantee (Theorem 4.2), pointwise-separable classes, with confidence term $\log\frac{\pi^2+6}{6\delta}$
-- statement:
--   Structural risk minimization learning guarantee (Theorem 4.2) with the confidence term sharpened from $\log\frac3\delta$ to $\log\frac{\pi^2+6}{6\delta}$.
--
--   Let $D$ be a probability distribution on a measurable space $X$, $c : X\to\{-1,+1\}$ a measurable target concept, and $(H_k)_{k\ge1}$ a nested family ($H_k\subseteq H_{k+1}$) of sets of measurable hypotheses $h : X\to\{-1,+1\}$, with $H=\bigcup_{k\ge1}H_k\neq\emptyset$. Every $H_k$ is pointwise separable, and its empirical Rademacher complexity is a measurable function of the sample. For $h\in H$ let $k(h)$ be the least index with $h\in H_{k(h)}$. Let $m\ge1$, and let $h_S^{SRM}$ be any selection rule that, for every sample $S$ of size $m$, returns a hypothesis of $H$ minimizing
--   $$F_k(h)=\widehat R_S(h)+\mathfrak R_m(H_k)+\sqrt{\frac{\log k}{m}}$$
--   over all $k\ge1$ and $h\in H_k$. Then for every $\delta\in(0,1)$, with probability at least $1-\delta$ over $S\sim D^m$,
--   $$R(h_S^{SRM})\le\inf_{h\in H}\Big(R(h)+2\,\mathfrak R_m(H_{k(h)})+\sqrt{\frac{\log k(h)}{m}}\Big)+\sqrt{\frac{2\log\frac{\pi^2+6}{6\delta}}{m}}.$$
--
--   In the book's proof the two failure probabilities are $\frac{\pi^2}{6}e^{-m\epsilon^2/2}$ for the uniform event (4.5) and $e^{-m\epsilon^2/2}$ for the single best-in-class hypothesis. The book bounds their sum by $3e^{-m\epsilon^2/2}$. Keeping the exact sum $\big(\frac{\pi^2}{6}+1\big)e^{-m\epsilon^2/2}$ yields the constant $\frac{\pi^2+6}{6}\approx2.645$ in place of $3$. This strengthens `srm_learning_guarantee_pointwise_separable`.
--
--   **Formalization Note.** The hypotheses are exactly those of `srm_learning_guarantee_pointwise_separable`. The probability of a possibly non-measurable event is Lean's outer measure.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, Theorem 4.2, p. 66 (proof pp. 66-67: union-bound display with sum 1/k^2 = pi^2/6, Eq. (4.5), and the final combination with constant 3)

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Theorem 4.2 (SRM learning guarantee; Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, p. 66) for pointwise-separable hypothesis sets, with the exact
union-bound constant `Σ 1/k² = π²/6` of the proof: the confidence term
`sqrt(2 log(3/δ)/m)` improves to `sqrt(2 log((π² + 6)/(6δ))/m)`. -/
theorem srm_learning_guarantee_pointwise_separable_pi_sq {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1)
    (hc_meas : Measurable c) (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHk_meas : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1))
    (m : ℕ) (hm : 0 < m)
    (hHk_sup : ∀ k, 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (hsep : ∀ k, 1 ≤ k → ∃ H0 : Set (X → ℝ), H0.Countable ∧ H0 ⊆ Hk k ∧
      ∀ h ∈ Hk k, ∃ q : ℕ → (X → ℝ), (∀ n, q n ∈ H0) ∧
        ∀ x, Filter.Tendsto (fun n => q n x) Filter.atTop (nhds (h x)))
    (hSRM : (Fin m → X) → (X → ℝ))
    (hSRM_mem : ∀ S, ∃ k, 1 ≤ k ∧ hSRM S ∈ Hk k)
    (hSRM_min : ∀ S, ∀ k, 1 ≤ k → ∀ h ∈ Hk k,
      EmpiricalError S c (hSRM S) + RademacherComplexity D (Hk (LeastIndex Hk (hSRM S))) m +
          Real.sqrt (Real.log (LeastIndex Hk (hSRM S)) / m) ≤
        EmpiricalError S c h + RademacherComplexity D (Hk k) m + Real.sqrt (Real.log k / m))
    (hHne : (⋃ k ≥ 1, Hk k).Nonempty)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | GeneralizationError D c (hSRM S) ≤
        sInf ((fun h => GeneralizationError D c h +
            2 * RademacherComplexity D (Hk (LeastIndex Hk h)) m +
            Real.sqrt (Real.log (LeastIndex Hk h) / m)) '' (⋃ k ≥ 1, Hk k)) +
        Real.sqrt (2 * Real.log ((Real.pi ^ 2 + 6) / (6 * δ)) / m)}).toReal := by sorry

end FoundationsML.ModelSelection
