-- Prove2me | Theorems.hex_5b.hex_e8.Thm_FoundationsML_ModelSelection_srm_oracle_comparison_pointwise_separable
-- name    : FoundationsML.ModelSelection.srm_oracle_comparison_pointwise_separable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:30:07.458058+00:00
-- url     : https://prove2.me/theorems/5be8499d-3500-4c54-bd1b-df45c99e7eb8
-- title:
--   SRM guarantee, oracle-comparison form (Theorem 4.2, separable classes)
-- statement:
--   The SRM learning guarantee in oracle-comparison form, for pointwise-separable hypothesis classes.
--
--   The setting is that of `srm_learning_guarantee_pointwise_separable`. $(H_k)_{k\ge1}$ is a nested family of pointwise-separable sets of measurable $\{-1,+1\}$-valued hypotheses, $c$ is a measurable target, $m\ge1$, $k(h)$ is the least index with $h\in H_k$, and $h_S^{SRM}$ minimizes $\widehat R_S(h)+\mathfrak R_m(H_k)+\sqrt{\log k/m}$ over all $k\ge1$ and $h\in H_k$. Fix any comparator $h^*\in\bigcup_{k\ge1}H_k$ and $\delta\in(0,1)$. Then with probability at least $1-\delta$,
--   $$R(h_S^{SRM})\le R(h^*)+2\,\mathfrak R_m(H_{k(h^*)})+\sqrt{\frac{\log k(h^*)}{m}}+\sqrt{\frac{2\log(3/\delta)}{m}}.$$
--
--   This is how Theorem 4.2 is read in the text. SRM performs, up to the price $\sqrt{\log k(h^*)/m}$ for not knowing the right class, as well as an oracle that knows the class $H_{k(h^*)}$ containing a good hypothesis $h^*$. The estimation-error term is that of ERM over $H_{k(h^*)}$ (Proposition 4.1). Taking $h^*$ close to the best-in-class hypothesis bounds the excess risk of SRM.
--
--   **Formalization Note.** Pointwise separability (`hsep`) is the measurability condition under which the per-class Rademacher bound holds; see `srm_learning_guarantee_pointwise_separable`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, Theorem 4.2 and the discussion following it, pp. 66-67

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Oracle-comparison form of Theorem 4.2 (SRM; Mohri, Rostamizadeh & Talwalkar, *Foundations of
Machine Learning*, 2nd ed., 2018, p. 66) for pointwise-separable classes: for any fixed
comparator `h*` in the union, with probability `≥ 1 - δ`,
`R(h_SRM) ≤ R(h*) + 2 R_m(H_{k(h*)}) + sqrt(log k(h*) / m) + sqrt(2 log(3/δ) / m)`. -/
theorem srm_oracle_comparison_pointwise_separable {X : Type*} [MeasurableSpace X] (D : Measure X)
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
    (hstar : X → ℝ) (hstar_mem : hstar ∈ ⋃ k ≥ 1, Hk k)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | GeneralizationError D c (hSRM S) ≤
        GeneralizationError D c hstar + 2 * RademacherComplexity D (Hk (LeastIndex Hk hstar)) m +
          Real.sqrt (Real.log (LeastIndex Hk hstar) / m) +
        Real.sqrt (2 * Real.log (3 / δ) / m)}).toReal := by sorry

end FoundationsML.ModelSelection
