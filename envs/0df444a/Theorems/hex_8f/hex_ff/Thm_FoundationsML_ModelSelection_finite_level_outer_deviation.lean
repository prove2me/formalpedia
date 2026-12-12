-- Prove2me | Theorems.hex_8f.hex_ff.Thm_FoundationsML_ModelSelection_finite_level_outer_deviation
-- name    : FoundationsML.ModelSelection.finite_level_outer_deviation
-- status  : Open
-- author  : @Jie Luo
-- created : 2026-12-12T02:24:03.817213+00:00
-- url     : https://prove2.me/theorems/8fff2107-927a-5100-b848-30338666dd3d
-- title:
--   SRM — simultaneous outer-probability deviation on finitely many relevant levels of a countably separated space
-- statement:
--   On a countably separated measurable input space $X$, let $D$ be a probability measure and $c$ a measurable binary target. Let $m\ge 3$ and consider a nested family of classes $H_k$ of measurable binary hypotheses for $1\le k<\exp(m)$. Suppose the empirical Rademacher complexity of each class is measurable on $X^m$. For $0<\delta<1$, show that the following simultaneous inequalities hold on a set of outer probability at least $1-2\delta/3$ under $D^m$:
--   $$
--   R(h)\le \widehat R_S(h)+\mathfrak R_m(H_k)+\sqrt{\frac{\log k}{m}}+
--   \sqrt{\frac{\log(3/\delta)}{2m}}
--   \qquad(1\le k<\exp(m),\ h\in H_k).
--   $$
--
--   Countably separated means that a countable family of measurable sets distinguishes any two distinct inputs. The family of hypotheses at each level may be uncountable. The question concerns the case where only the sign-averaged empirical complexity is assumed measurable. The deviation supremum itself and its two-sample analogue are not assumed measurable. In particular one cannot directly take an ordinary union bound over nonmeasurable exceptions.
--
--   This is the part of the SRM argument that controls generalization of the selected hypothesis. A further $\delta/3$ is available for the one-sided empirical deviation of a fixed comparator. The cutoff excludes only levels where the index penalty alone is at least one.
-- source:
--   Auxiliary outer-probability form of the argument for Theorem 4.2, Eq. (4.5), Mohri, Rostamizadeh and Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press, 2018, pp. 66–67. This formulation isolates the regularity question in srm_learning_guarantee_v2.

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2

open MeasureTheory
open FoundationsML.ModelSelection Set Classical

theorem FoundationsML.ModelSelection.finite_level_outer_deviation {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (Hk : ℕ → Set (X → ℝ))
    (m : ℕ) (hm : 3 ≤ m)
    (hHk : ∀ k : ℕ, 1 ≤ k → Real.log k < m → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHk_meas : ∀ k : ℕ, 1 ≤ k → Real.log k < m → ∀ h ∈ Hk k, Measurable h)
    (hNested : ∀ k : ℕ, 1 ≤ k → Real.log (k+1 : ℕ) < m → Hk k ⊆ Hk (k + 1))
    (hHk_sup : ∀ k : ℕ, 1 ≤ k → Real.log k < m →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 - 2 * δ / 3 ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | ∀ k : ℕ, 1 ≤ k → Real.log k < m → ∀ h ∈ Hk k,
        GeneralizationError D c h ≤ EmpiricalError S c h + RademacherComplexity D (Hk k) m +
          Real.sqrt (Real.log k / m) + Real.sqrt (Real.log (3 / δ) / (2 * m))}).toReal := by sorry
