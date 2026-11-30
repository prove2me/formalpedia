-- Prove2me | Theorems.hex_6c.hex_ba.Thm_FoundationsML_ModelSelection_srm_learning_guarantee_of_uniform_deviation
-- name    : FoundationsML.ModelSelection.srm_learning_guarantee_of_uniform_deviation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:33:08.971306+00:00
-- url     : https://prove2.me/theorems/6cba4f03-ee51-4ca0-8307-66867aeea426
-- title:
--   SRM learning guarantee (Theorem 4.2) from per-class Rademacher bounds
-- statement:
--   Structural risk minimization learning guarantee (Theorem 4.2), **conditional on the per-class Rademacher bound**: the union-bound argument of the book's proof, isolated from the per-class concentration step.
--
--   The setting is that of `srm_learning_guarantee_v2`. $(H_k)_{k\ge1}$ is a nested family of sets of measurable $\{-1,+1\}$-valued hypotheses, $c$ is a measurable target, $m\ge1$, $k(h)$ is the least index with $h\in H_k$, and $h_S^{SRM}$ minimizes $F_k(h)=\widehat R_S(h)+\mathfrak R_m(H_k)+\sqrt{\log k/m}$ over all $k\ge1$ and $h\in H_k$. Assume in addition that every nonempty $H_k$ satisfies the binary Rademacher bound (Theorem 3.5): for every $\delta'\in(0,1)$ the event
--   $$\Big\{S:\ \forall h\in H_k,\ R(h)\le\widehat R_S(h)+\mathfrak R_m(H_k)+\sqrt{\tfrac{\log(1/\delta')}{2m}}\Big\}$$
--   is measurable and has probability at least $1-\delta'$. Then for every $\delta\in(0,1)$, with probability at least $1-\delta$,
--   $$R(h_S^{SRM})\le\inf_{h\in H}\Big(R(h)+2\,\mathfrak R_m(H_{k(h)})+\sqrt{\frac{\log k(h)}{m}}\Big)+\sqrt{\frac{2\log(3/\delta)}{m}}.$$
--
--   This isolates the new content of Theorem 4.2 — the countable union bound with weights $1/k^2$ (Eq. 4.5), the comparison through the argmin property of $h_S^{SRM}$, and the infimum over the whole union — from the per-class concentration. The latter holds under the measurability conditions of `binary_uniform_deviation_pointwise` or `binary_uniform_deviation_measurable`, but is not implied by the hypotheses of `srm_learning_guarantee_v2` alone.
--
--   **Formalization Note.** All hypotheses and the conclusion are copied verbatim from `srm_learning_guarantee_v2`; the only addition is `hUD`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, Theorem 4.2 and proof, pp. 66-67, Eq. (4.5)

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Theorem 4.2 (SRM; Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed.,
2018, p. 66), conditional form: the union-bound argument of the book's proof (Eq. 4.5), assuming
that each nonempty `H_k` satisfies the binary Rademacher bound (Theorem 3.5) with a measurable
good event (`hUD`). Otherwise identical to `srm_learning_guarantee_v2`. -/
theorem srm_learning_guarantee_of_uniform_deviation {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1)
    (hc_meas : Measurable c) (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHk_meas : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1))
    (m : ℕ) (hm : 0 < m)
    (hHk_sup : ∀ k, 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (hUD : ∀ k, 1 ≤ k → (Hk k).Nonempty → ∀ δ' : ℝ, 0 < δ' → δ' < 1 →
      MeasurableSet {S : Fin m → X | ∀ h ∈ Hk k, GeneralizationError D c h ≤
        EmpiricalError S c h + RademacherComplexity D (Hk k) m +
          Real.sqrt (Real.log (1 / δ') / (2 * m))} ∧
      (1 - δ') ≤ (Measure.pi (fun _ : Fin m => D) {S : Fin m → X | ∀ h ∈ Hk k,
        GeneralizationError D c h ≤ EmpiricalError S c h + RademacherComplexity D (Hk k) m +
          Real.sqrt (Real.log (1 / δ') / (2 * m))}).toReal)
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
        Real.sqrt (2 * Real.log (3 / δ) / m)}).toReal := by sorry

end FoundationsML.ModelSelection
