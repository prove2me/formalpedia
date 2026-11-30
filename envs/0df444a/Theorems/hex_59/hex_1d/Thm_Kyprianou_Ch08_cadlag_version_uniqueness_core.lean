-- Prove2me | Theorems.hex_59.hex_1d.Thm_Kyprianou_Ch08_cadlag_version_uniqueness_core
-- name    : Kyprianou.Ch08.cadlag_version_uniqueness_core
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T12:59:00.896435+00:00
-- url     : https://prove2.me/theorems/591d7e30-d41a-5df0-920c-9e2fb5dd2f5a
-- title:
--   Almost-sure right continuity plus pointwise almost-everywhere agreement gives simultaneous almost-everywhere agreement
-- statement:
--   Let $(\Omega, \mathcal{F}, P)$ be a measured space, let $I, J : \mathbb{R}_{\ge 0} \to \Omega \to \mathbb{R}$, and assume that for almost every $\omega$ the paths $s \mapsto I(s,\omega)$ and $s \mapsto J(s,\omega)$ are right-continuous at every time, in the sense that $I(\cdot,\omega)$ and $J(\cdot,\omega)$ are continuous at $t$ relative to $[t,\infty)$. Assume moreover that for each fixed time $t$ the two paths agree for almost every $\omega$. Then the two paths agree simultaneously, for almost every $\omega$ and for every time $t$:
--   $$\forall^{\mathrm{a.e.}}\,\omega,\ \forall t \in \mathbb{R}_{\ge 0},\quad I(t,\omega) = J(t,\omega).$$
--
--   The point of the lemma is that the null set on which the two paths may differ is allowed to depend on $t$, and the lemma removes that dependence. The exceptional sets are collected in three pieces: the null set on which right-continuity of $I$ fails, the null set on which right-continuity of $J$ fails, and the countable union, over rational times, of the null sets on which the two values differ. Outside their union each path is right-continuous everywhere and the two paths agree at every rational time, so right-continuity forces agreement at every time.
-- source:
--   Prove2Me platform lemma (L4 of the GOU version-uniqueness ladder). Mathlib ae_iff (Mathlib/MeasureTheory/OuterMeasure/AE.lean:80), measure_iUnion_null (Mathlib/MeasureTheory/Measure/MeasureSpaceDef.lean), measure_union_null (Mathlib/MeasureTheory/OuterMeasure/Basic.lean:128) at Mathlib rev 0df444a360eaa60ab8c11dca51a86af692955474

import Mathlib
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.NNReal.Defs
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.cadlag_version_uniqueness_core
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {I J : ℝ≥0 → Ω → ℝ}
    (hrcI : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt (fun s : ℝ≥0 => I s ω) (Set.Ici t) t)
    (hrcJ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt (fun s : ℝ≥0 => J s ω) (Set.Ici t) t)
    (hag : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, I t ω = J t ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, I t ω = J t ω := by
  sorry
