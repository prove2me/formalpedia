-- Prove2me | Theorems.hex_d8.hex_bc.Thm_Kyprianou_Ch08_right_cont_dense_transfer
-- name    : Kyprianou.Ch08.right_cont_dense_transfer
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T12:58:47.630652+00:00
-- url     : https://prove2.me/theorems/d8bc913c-e3d2-54a2-bf82-cd364c514d17
-- title:
--   Right-continuity plus agreement on the rational times gives agreement at the point
-- statement:
--   Let $X$ be a type, let $I, J : \mathbb{R}_{\ge 0} \to X \to \mathbb{R}$, and fix $t \in \mathbb{R}_{\ge 0}$ and $\omega \in X$. Suppose that for this path $\omega$ the maps $I(\cdot,\omega)$ and $J(\cdot,\omega)$ are right-continuous at $t$, that is, continuous at $t$ relative to $[t,\infty)$, and that they agree at every rational time: $I(\mathrm{toNNReal}\,q,\omega) = J(\mathrm{toNNReal}\,q,\omega)$ for all $q \in \mathbb{Q}$. Then they agree at $t$ itself:
--   $$I(t,\omega) = J(t,\omega).$$
--
--   Note that for $q < 0$ the time $\mathrm{toNNReal}\,q$ is $0$, so the hypothesis also includes agreement at time $0$; no restriction on the sign of $q$ is needed. The argument supposes $I(t,\omega) < J(t,\omega)$, separates the two values by their midpoint $c = (I(t,\omega) + J(t,\omega))/2$, and uses right-continuity to obtain $t < b$ and $t < b'$ with $I(s,\omega) < c < J(s,\omega)$ for $s \in (t, \min b b']$. A rational $r$ with $t < r < \min b b'$ exists by density of $\mathbb{Q}$ in $\mathbb{R}$, and at that rational time the two values are equal, a contradiction.
-- source:
--   Prove2Me platform lemma (L3 of the GOU version-uniqueness ladder). Mathlib mem_nhdsGE_iff_exists_Ico_subset (Mathlib/Topology/Order/LeftRightNhds.lean:292), exists_rat_btwn (Mathlib/Algebra/Order/Archimedean/Basic.lean:371), Real.coe_toNNReal (Mathlib/Data/NNReal/Defs.lean:158) at Mathlib rev 0df444a360eaa60ab8c11dca51a86af692955474

import Mathlib
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.NNReal.Defs
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.right_cont_dense_transfer
    {α : Type} {I J : ℝ≥0 → α → ℝ} {t : ℝ≥0} {ω : α}
    (hI : ContinuousWithinAt (fun s : ℝ≥0 => I s ω) (Set.Ici t) t)
    (hJ : ContinuousWithinAt (fun s : ℝ≥0 => J s ω) (Set.Ici t) t)
    (hq : ∀ q : ℚ, I ((q : ℝ).toNNReal) ω = J ((q : ℝ).toNNReal) ω) :
    I t ω = J t ω := by
  sorry
