-- Prove2me | Theorems.hex_7a.hex_e9.Thm_FoundationsML_ModelSelection_srm_learning_guarantee_countable_domain
-- name    : FoundationsML.ModelSelection.srm_learning_guarantee_countable_domain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:15:16.373655+00:00
-- url     : https://prove2.me/theorems/7ae97d71-f092-4d8b-a64b-66dfcd3c8b07
-- title:
--   SRM learning guarantee (Theorem 4.2) over a countable input space
-- statement:
--   The structural risk minimization guarantee (Theorem 4.2) over a countable input space.
--
--   Let $X$ be a **countable** measurable space, $D$ a probability distribution on $X$, $c:X\to\{-1,+1\}$ a measurable target, and $(H_k)_{k\ge1}$ a nested family of (arbitrary, possibly uncountable) sets of measurable $\{-1,+1\}$-valued hypotheses with nonempty union $H=\bigcup_kH_k$. Let $m\ge1$, let $k(h)$ be the least index with $h\in H_k$, and let $h_S^{SRM}$ minimize $\widehat R_S(h)+\mathfrak R_m(H_k)+\sqrt{\log k/m}$ over all $k\ge1$ and $h\in H_k$. Then for every $\delta\in(0,1)$, with probability at least $1-\delta$ over $S\sim D^m$,
--   $$R(h_S^{SRM})\le\inf_{h\in H}\Big(R(h)+2\,\mathfrak R_m(H_{k(h)})+\sqrt{\frac{\log k(h)}{m}}\Big)+\sqrt{\frac{2\log(3/\delta)}{m}}.$$
--
--   On a countable domain no regularity condition on the hypothesis classes is needed: every class of real functions on $X$ is pointwise separable, so the measurability caveat implicit in the book's use of Theorem 3.5 disappears, and the guarantee holds for all nested families.
--
--   **Formalization Note.** All hypotheses of `srm_learning_guarantee_v2` are kept; the only addition is the instance `[Countable X]`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, Theorem 4.2, p. 66 (specialized to countable input space X)

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Theorem 4.2 (SRM learning guarantee; Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, p. 66) over a countable input space `X`, for arbitrary nested classes.
Otherwise identical to `srm_learning_guarantee_v2`. -/
theorem srm_learning_guarantee_countable_domain {X : Type*} [MeasurableSpace X] [Countable X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1)
    (hc_meas : Measurable c) (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHk_meas : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1))
    (m : ℕ) (hm : 0 < m)
    (hHk_sup : ∀ k, 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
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
