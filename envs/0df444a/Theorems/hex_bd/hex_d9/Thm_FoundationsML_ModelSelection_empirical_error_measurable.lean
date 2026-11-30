-- Prove2me | Theorems.hex_bd.hex_d9.Thm_FoundationsML_ModelSelection_empirical_error_measurable
-- name    : FoundationsML.ModelSelection.empirical_error_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:06:34.182858+00:00
-- url     : https://prove2.me/theorems/bdd9fb0d-50ce-40e8-94f0-e2e2e6852aaf
-- title:
--   Empirical error of a fixed hypothesis is measurable in the sample
-- statement:
--   The empirical error of a fixed hypothesis is a measurable function of the sample.
--
--   Let $X$ be a measurable space, and let $c,h:X\to\mathbb R$ be measurable (a target and a hypothesis). For every $m\in\mathbb N$, the map
--   $$S=(x_1,\dots,x_m)\ \longmapsto\ \widehat R_S(h)=\frac1m\,\big|\{i:h(x_i)\ne c(x_i)\}\big|$$
--   is measurable on $X^m$ with the product $\sigma$-algebra.
--
--   For a fixed hypothesis, events such as $\{S:\widehat R_S(h)\le R(h)+t\}$ are therefore measurable. This is used for the comparison hypothesis in the proof of the SRM guarantee (Theorem 4.2) and for each candidate on the validation sample in the proof of Theorem 4.4. The supremum over an uncountable class need not be measurable, which is why the class-level events require extra hypotheses.
--
--   **Formalization Note.** The count is written as a finite sum of indicator functions of the measurable sets $\{S:h(x_i)\ne c(x_i)\}$, which are preimages of $\{h\ne c\}$ under the coordinate projections.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Definition 2.2 (p. 11); measurability of the events in the proofs of Theorems 4.2 (p. 67) and 4.4 (pp. 69-70)

import Mathlib
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- The empirical error `R̂_S(h)` of a fixed measurable hypothesis is a measurable function of the
sample `S ∈ X^m` (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018,
Definition 2.2). This makes the fixed-hypothesis events in the proofs of Theorems 4.2 and 4.4
measurable. -/
theorem empirical_error_measurable {X : Type*} [MeasurableSpace X] (c h : X → ℝ)
    (hc : Measurable c) (hh : Measurable h) (m : ℕ) :
    Measurable (fun S : Fin m → X => EmpiricalError S c h) := by sorry

end FoundationsML.ModelSelection
