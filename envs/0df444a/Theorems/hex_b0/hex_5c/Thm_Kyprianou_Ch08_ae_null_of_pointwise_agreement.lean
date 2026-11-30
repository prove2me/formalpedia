-- Prove2me | Theorems.hex_b0.hex_5c.Thm_Kyprianou_Ch08_ae_null_of_pointwise_agreement
-- name    : Kyprianou.Ch08.ae_null_of_pointwise_agreement
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T12:31:49.86377+00:00
-- url     : https://prove2.me/theorems/b05cf868-85b1-5165-8a40-7c55124cf9e2
-- title:
--   Almost-everywhere implies a null exceptional set
-- statement:
--   Let $(X, \mu)$ be a measured space and $p : X \to \mathrm{Prop}$ a predicate that holds almost everywhere with respect to $\mu$. Then the set of points where $p$ fails to hold is $\mu$-null: $\mu\{x \mid \neg p(x)\} = 0$.
--
--   This is the standard bridge between the almost-everywhere filter and the null-set formulation: a property that holds $\mu$-almost everywhere fails only on a $\mu$-null set. It is the form in which almost-everywhere hypotheses must be consumed when a single null set has to serve as the exceptional set for an uncountable family of conditions.
-- source:
--   Prove2Me platform lemma (L1 of the GOU version-uniqueness ladder); Mathlib MeasureTheory.ae_iff (Mathlib/MeasureTheory/OuterMeasure/AE.lean:80) at Mathlib rev 0df444a360eaa60ab8c11dca51a86af692955474

import Mathlib
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Algebra.Order.Archimedean.Basic
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.ae_null_of_pointwise_agreement
    {α : Type} [MeasurableSpace α] (μ : Measure α) {p : α → Prop}
    (h : ∀ᵐ a ∂μ, p a) : μ { a | ¬ p a } = 0 := by
  sorry
