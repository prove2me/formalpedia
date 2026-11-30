-- Prove2me | Theorems.hex_be.hex_59.Thm_FoundationsML_ModelSelection_srm_argmin_iff_least_index
-- name    : FoundationsML.ModelSelection.srm_argmin_iff_least_index
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:00:39.670761+00:00
-- url     : https://prove2.me/theorems/be599cab-bc44-5160-b559-83f889edfb67
-- title:
--   SRM solution: argmin over pairs $(k,h)$ = argmin of $F_{k(h)}(h)$ over $H$
-- statement:
--   The two definitions of the SRM solution coincide.
--
--   Let $D$ be a probability distribution on a measurable space $X$, let $c$ be a target, and let $(H_k)_{k\ge1}$ be a nested family of sets of $\{-1,+1\}$-valued hypotheses whose empirical Rademacher complexities are measurable functions of the sample. Fix a sample $S$ of size $m$, write $F_k(h)=\widehat R_S(h)+\mathfrak R_m(H_k)+\sqrt{\log k/m}$, and let $k(h)$ be the least index with $h\in H_k$. For any hypothesis $g$, the following are equivalent:
--
--   1. $F_{k(g)}(g)\le F_k(h)$ for every $k\ge1$ and every $h\in H_k$;
--   2. $F_{k(g)}(g)\le F_{k(h)}(h)$ for every $h\in H=\bigcup_{k\ge1}H_k$.
--
--   The book defines the SRM solution as $h_S^{SRM}=\operatorname{argmin}_{k\ge1,\,h\in H_k}F_k(h)$, and then works with $F_{k(h)}(h)$ for $h\in H$. This lemma shows that the two descriptions agree. It also shows that the hypothesis `hSRM_min` of the SRM statements is the book's definition.
--
--   **Formalization Note.** The direction (2)⇒(1) uses `srm_objective_least_index_le`, which requires nestedness and the measurability hypothesis `hHk_sup`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, p. 66 (definition of the SRM solution, Eq. (4.4))

import Mathlib
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- The two formulations of the SRM solution agree (Mohri, Rostamizadeh & Talwalkar, *Foundations
of Machine Learning*, 2nd ed., 2018, Section 4.3, p. 66): for nested binary classes with measurable
empirical complexity, `g` minimizes `F_k(h)` over all pairs `(k, h)` with `h ∈ H_k` (evaluated
at `(k(g), g)`) iff it minimizes `F_{k(h)}(h)` over `h ∈ ⋃_k H_k`. -/
theorem srm_argmin_iff_least_index {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → ℝ) (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1)) (m : ℕ)
    (hHk_sup : ∀ k, 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (S : Fin m → X) (g : X → ℝ) :
    (∀ k, 1 ≤ k → ∀ h ∈ Hk k,
      EmpiricalError S c g + RademacherComplexity D (Hk (LeastIndex Hk g)) m +
          Real.sqrt (Real.log (LeastIndex Hk g) / m) ≤
        EmpiricalError S c h + RademacherComplexity D (Hk k) m + Real.sqrt (Real.log k / m)) ↔
    (∀ h ∈ ⋃ k ≥ 1, Hk k,
      EmpiricalError S c g + RademacherComplexity D (Hk (LeastIndex Hk g)) m +
          Real.sqrt (Real.log (LeastIndex Hk g) / m) ≤
        EmpiricalError S c h + RademacherComplexity D (Hk (LeastIndex Hk h)) m +
          Real.sqrt (Real.log (LeastIndex Hk h) / m)) := by sorry

end FoundationsML.ModelSelection
