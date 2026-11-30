-- Prove2me | Theorems.hex_88.hex_d3.Thm_FoundationsML_ModelSelection_srm_learning_guarantee_countable
-- name    : FoundationsML.ModelSelection.srm_learning_guarantee_countable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:08:57.317053+00:00
-- url     : https://prove2.me/theorems/88d3593b-ba32-5c0b-8200-aff8151a1146
-- title:
--   SRM learning guarantee (Theorem 4.2) for countable classes
-- statement:
--   The structural risk minimization guarantee (Theorem 4.2) for countable hypothesis classes.
--
--   Let $D$ be a probability distribution on a measurable space $X$, let $c:X\to\{-1,+1\}$ be a measurable target, and let $(H_k)_{k\ge1}$ be a nested family of **countable** sets of measurable $\{-1,+1\}$-valued hypotheses, with nonempty union $H=\bigcup_kH_k$. Let $m\ge1$, let $k(h)$ be the least index with $h\in H_k$, and let $h_S^{SRM}$ minimize $\widehat R_S(h)+\mathfrak R_m(H_k)+\sqrt{\log k/m}$ over all $k\ge1$ and $h\in H_k$. Then for every $\delta\in(0,1)$, with probability at least $1-\delta$,
--   $$R(h_S^{SRM})\le\inf_{h\in H}\Big(R(h)+2\,\mathfrak R_m(H_{k(h)})+\sqrt{\frac{\log k(h)}{m}}\Big)+\sqrt{\frac{2\log(3/\delta)}{m}}.$$
--
--   This covers in particular finite hypothesis classes, the typical setting of model selection over a sequence of finite models. Countability removes the measurability issue in the per-class Rademacher bound, so the book's proof goes through verbatim.
--
--   **Formalization Note.** All hypotheses of `srm_learning_guarantee_v2` are kept; the only addition is countability of each $H_k$ (`hcount`). A countable class is pointwise separable (take $H_0=H_k$ and constant sequences), so this is a special case of `srm_learning_guarantee_pointwise_separable`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, Theorem 4.2, p. 66 (specialized to countable H_k)

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Theorem 4.2 (SRM learning guarantee; Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, p. 66) for countable hypothesis classes `H_k` (e.g. finite classes).
Otherwise identical to `srm_learning_guarantee_v2`. -/
theorem srm_learning_guarantee_countable {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1)
    (hc_meas : Measurable c) (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHk_meas : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1))
    (m : ℕ) (hm : 0 < m)
    (hHk_sup : ∀ k, 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (hcount : ∀ k, 1 ≤ k → (Hk k).Countable)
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
