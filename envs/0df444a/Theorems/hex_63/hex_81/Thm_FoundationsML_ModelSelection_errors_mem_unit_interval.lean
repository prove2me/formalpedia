-- Prove2me | Theorems.hex_63.hex_81.Thm_FoundationsML_ModelSelection_errors_mem_unit_interval
-- name    : FoundationsML.ModelSelection.errors_mem_unit_interval
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:51:07.010206+00:00
-- url     : https://prove2.me/theorems/6381b4dc-48f9-4558-bbc0-c02e7f7b60f1
-- title:
--   Generalization and empirical errors lie in $[0,1]$
-- statement:
--   Generalization error and empirical error take values in $[0,1]$.
--
--   Let $D$ be a probability distribution on a measurable space $X$, and let $c,h:X\to Y$ be a target and a hypothesis. Then the generalization error $R(h)=\Pr_{x\sim D}[h(x)\ne c(x)]$ satisfies
--   $$0\le R(h)\le1,$$
--   and for every $m\in\mathbb N$ and every sample $S=(x_1,\dots,x_m)$, the empirical error $\widehat R_S(h)=\frac1m\,\big|\{i:h(x_i)\ne c(x_i)\}\big|$ satisfies
--   $$0\le\widehat R_S(h)\le1.$$
--
--   These elementary bounds are used throughout Chapter 4. In the proof of the SRM guarantee (Theorem 4.2), the quantity minimized in the bound, $R(h)+2\mathfrak R_m(H_{k(h)})+\sqrt{\log k(h)/m}$, is nonnegative, so the infimum over $H$ is a well-defined real number.
--
--   **Formalization Note.** $R$ is the real number obtained from the outer measure of the disagreement set; the bound $R(h)\le1$ needs no measurability of that set. For $m=0$ the empirical error is $0$ by Lean's convention for division by zero.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Definitions 2.1-2.2 (pp. 10-11); used in the proof of Theorem 4.2, Section 4.3, p. 67

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Generalization and empirical errors lie in `[0, 1]` (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Definitions 2.1-2.2). In the proof of
Theorem 4.2 (p. 67) this makes the comparison quantity
`R(h) + 2 R_m(H_{k(h)}) + sqrt(log k(h)/m)` bounded below, so its infimum over `H` is finite. -/
theorem errors_mem_unit_interval {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → Y) :
    (0 ≤ GeneralizationError D c h ∧ GeneralizationError D c h ≤ 1) ∧
    ∀ (m : ℕ) (S : Fin m → X), 0 ≤ EmpiricalError S c h ∧ EmpiricalError S c h ≤ 1 := by sorry

end FoundationsML.ModelSelection
