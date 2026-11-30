-- Prove2me | Theorems.hex_7f.hex_93.Thm_FoundationsML_ModelSelection_rademacher_complexity_mem_unit_interval_binary
-- name    : FoundationsML.ModelSelection.rademacher_complexity_mem_unit_interval_binary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:48:35.377097+00:00
-- url     : https://prove2.me/theorems/7f932511-af43-5dd2-b89d-29edb4746756
-- title:
--   Rademacher complexities of a binary class lie in $[0,1]$
-- statement:
--   The empirical and expected Rademacher complexities of a nonempty class of binary classifiers lie in $[0,1]$.
--
--   Let $D$ be a probability distribution on a measurable space $X$, let $m\in\mathbb N$, and let $H$ be a nonempty set of $\{-1,+1\}$-valued functions on $X$. Then for every sample $S\in X^m$,
--   $$0\le\widehat{\mathfrak R}_S(H)\le1,$$
--   and consequently
--   $$0\le\mathfrak R_m(H)\le1.$$
--
--   The upper bound holds because every correlation $\frac1m\sum_i\sigma_ih(x_i)$ with $\pm1$ signs and values is at most $1$. The lower bound holds because the supremum dominates the value at a fixed hypothesis, which has mean zero over the signs. In the SRM objective $F_k(h)=\widehat R_S(h)+\mathfrak R_m(H_k)+\sqrt{\log k/m}$ (Section 4.3), the complexity penalty therefore lies in $[0,1]$, so the objective is bounded below by $0$ and SRM is well posed.
--
--   **Formalization Note.** No measurability of $S\mapsto\widehat{\mathfrak R}_S(H)$ is assumed. If it is not integrable, the Bochner integral $\mathfrak R_m(H)$ is $0$ by convention, which still lies in $[0,1]$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Definitions 3.1-3.2 (pp. 30-31); SRM objective, Section 4.3, p. 66

import Mathlib
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Range of the Rademacher complexity of a nonempty `{−1,+1}`-valued class (Mohri, Rostamizadeh
& Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Definitions 3.1-3.2): both the
empirical complexity `R̂_S(H)` and the complexity `R_m(H)` lie in `[0, 1]`. These bound the
complexity penalty in the SRM objective `F_k` (Section 4.3, p. 66). -/
theorem rademacher_complexity_mem_unit_interval_binary {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (m : ℕ) (H : Set (X → ℝ)) (hne : H.Nonempty) (hH : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1) :
    (∀ S : Fin m → X, 0 ≤ EmpiricalRademacherComplexity H S ∧
      EmpiricalRademacherComplexity H S ≤ 1) ∧
    0 ≤ RademacherComplexity D H m ∧ RademacherComplexity D H m ≤ 1 := by sorry

end FoundationsML.ModelSelection
