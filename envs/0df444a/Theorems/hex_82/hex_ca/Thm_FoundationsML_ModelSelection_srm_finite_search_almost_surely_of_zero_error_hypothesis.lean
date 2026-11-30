-- Prove2me | Theorems.hex_82.hex_ca.Thm_FoundationsML_ModelSelection_srm_finite_search_almost_surely_of_zero_error_hypothesis
-- name    : FoundationsML.ModelSelection.srm_finite_search_almost_surely_of_zero_error_hypothesis
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:10:33.87184+00:00
-- url     : https://prove2.me/theorems/82ca6802-22d3-56c2-8195-24904e0d5e0c
-- title:
--   SRM search is almost surely finite when $H_{k_0}$ contains a zero-error hypothesis
-- statement:
--   If some hypothesis set $H_{k_0}$ contains a classifier with zero error, then almost surely SRM never needs to inspect indices beyond $k_0$.
--
--   Let $D$ be a probability distribution on a measurable space $X$, $c:X\to\mathbb R$ the target, and $(H_k)_{k\ge1}$ a nested family of sets of $\{-1,+1\}$-valued hypotheses whose empirical Rademacher complexities are measurable functions of the sample. For a sample $S\sim D^m$ write
--   $$F_k(h)=\widehat R_S(h)+\mathfrak R_m(H_k)+\sqrt{\frac{\log k}{m}}$$
--   for the SRM objective. Suppose $h_0\in H_{k_0}$, $k_0\ge1$, has a measurable disagreement set and $R(h_0)=0$. Then
--   $$\mathop{\mathbb P}_{S\sim D^m}\Big[\forall k\ge k_0,\ \forall h\in H_k:\ F_{k_0}(h_0)\le F_k(h)\Big]=1 .$$
--
--   This makes precise the remark after (4.6) that the empirical error of the ERM solution for $H_{k_0}$ is zero "in particular if $H_{k_0}$ contains the Bayes" classifier, in which case only finitely many indices need to be considered. With deterministic labels the Bayes error is $0$. A zero-error hypothesis has zero empirical error with probability $(1-R(h_0))^m=1$ (`zero_empirical_error_probability`), and on that event the SRM objective at $(k_0,h_0)$ is dominated by every objective at larger indices (`srm_zero_empirical_error_truncation`).
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, remark after Eq. (4.6), p. 67

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- SRM needs only finitely many indices almost surely when `H_{k₀}` contains a hypothesis with
zero error (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018,
Section 4.3, remark after (4.6), p. 67): if `h₀ ∈ H_{k₀}` has `R(h₀) = 0`, then with probability
one over `S ∼ D^m`, `F_{k₀}(h₀) ≤ F_k(h)` for all `k ≥ k₀` and `h ∈ H_k`, where
`F_k(h) = R̂_S(h) + 𝔑_m(H_k) + sqrt(log k / m)`. -/
theorem srm_finite_search_almost_surely_of_zero_error_hypothesis {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → ℝ) (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1)) (m : ℕ)
    (hHk_sup : ∀ k, 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (k₀ : ℕ) (hk₀ : 1 ≤ k₀) (h₀ : X → ℝ) (hh₀ : h₀ ∈ Hk k₀)
    (hA : MeasurableSet {x | h₀ x ≠ c x}) (hR : GeneralizationError D c h₀ = 0) :
    (Measure.pi (fun _ : Fin m => D) {S : Fin m → X | ∀ k, k₀ ≤ k → ∀ h ∈ Hk k,
      EmpiricalError S c h₀ + RademacherComplexity D (Hk k₀) m + Real.sqrt (Real.log k₀ / m) ≤
        EmpiricalError S c h + RademacherComplexity D (Hk k) m +
          Real.sqrt (Real.log k / m)}).toReal = 1 := by sorry

end FoundationsML.ModelSelection
