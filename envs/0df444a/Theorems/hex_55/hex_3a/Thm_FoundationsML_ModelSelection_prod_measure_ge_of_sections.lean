-- Prove2me | Theorems.hex_55.hex_3a.Thm_FoundationsML_ModelSelection_prod_measure_ge_of_sections
-- name    : FoundationsML.ModelSelection.prod_measure_ge_of_sections
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:29:36.66806+00:00
-- url     : https://prove2.me/theorems/553a1490-af65-4eb8-a6f3-9dcdedc6d6f6
-- title:
--   Outer-measure Tonelli lower bound via sections
-- statement:
--   A lower bound for the product (outer) measure of an arbitrary set through its sections.
--
--   Let $(\alpha,\mu)$ and $(\beta,\nu)$ be measure spaces with $\nu$ s-finite, and let $E\subseteq\alpha\times\beta$ be **any** set, not necessarily measurable. If for some $a\in[0,\infty]$ every section $E_x=\{y:(x,y)\in E\}$ satisfies $\nu(E_x)\ge a$, where $\nu$ denotes the outer measure for non-measurable sets, then
--   $$(\mu\otimes\nu)(E)\ \ge\ a\,\mu(\alpha),$$
--   where $(\mu\otimes\nu)(E)$ is the outer measure of $E$.
--
--   This lets one conclude "with probability at least $1-\delta$" for an event that depends on a first sample $S_1$ through arbitrary, possibly non-measurable, selection rules, as long as for every fixed $S_1$ the event has probability at least $1-\delta$ over an independent second sample $S_2$. This is the situation of cross-validation, where hypotheses trained on $S_1$ are evaluated on a validation sample $S_2$ (Theorem 4.4).
-- source:
--   Standard measure theory (Tonelli's theorem applied to a measurable hull); used for the validation-sample argument in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., 2018, proof of Theorem 4.4, pp. 69-70

import Mathlib

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Outer-measure Tonelli lower bound: if every section `{y | (x, y) ∈ E}` of an arbitrary
(possibly non-measurable) set `E` has `ν`-measure at least `a`, then the outer measure of `E`
under `μ ⊗ ν` is at least `a · μ(univ)`. -/
theorem prod_measure_ge_of_sections {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] (E : Set (α × β)) (a : ENNReal)
    (h : ∀ x, a ≤ ν (Prod.mk x ⁻¹' E)) :
    a * μ Set.univ ≤ (μ.prod ν) E := by sorry

end FoundationsML.ModelSelection
