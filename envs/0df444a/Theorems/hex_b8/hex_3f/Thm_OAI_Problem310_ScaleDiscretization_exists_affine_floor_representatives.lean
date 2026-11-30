-- Prove2me | Theorems.hex_b8.hex_3f.Thm_OAI_Problem310_ScaleDiscretization_exists_affine_floor_representatives
-- name    : OAI.Problem310.ScaleDiscretization.exists_affine_floor_representatives
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-16T04:34:38.000553+00:00
-- url     : https://prove2.me/theorems/b83fbd03-aaff-4290-b906-b5dee9fed0d0
-- title:
--   Few common representatives for the floors of finitely many nondecreasing affine functions
-- statement:
--   Let $\iota$ be a finite index set, let $a\le b$ be real numbers, and let $u_i,v_i\in\mathbb{R}$ for $i\in\iota$, with $v_i\ge0$ for every $i$. Consider the nondecreasing affine functions $t\mapsto u_i+v_it$ on $[a,b]$.
--
--   **Theorem.** There is a finite set $R\subseteq[a,b]$ with
--
--   $$|R|\le 1+\sum_{i\in\iota}\bigl\lceil v_i(b-a)\bigr\rceil$$
--
--   such that for every $t\in[a,b]$ there is $t'\in R$ with $\lfloor u_i+v_it'\rfloor=\lfloor u_i+v_it\rfloor$ simultaneously for all $i\in\iota$.
--
--   Thus the vector of integer parts $\bigl(\lfloor u_i+v_it\rfloor\bigr)_{i\in\iota}$ takes at most $1+\sum_i\lceil v_i(b-a)\rceil$ values on $[a,b]$, and each value is attained on a fixed finite subset of the interval. The bound depends only on the total displacements $v_i(b-a)$, not on the offsets $u_i$.
--
--   **Formalization Note** The bound is stated as `(1 + ∑ i, ⌈v i * (b - a)⌉).toNat`; since $v_i\ge0$ and $b\ge a$, every ceiling is nonnegative, so the truncation at $0$ is immaterial.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/MeasureTheory/DyadicAvoidance/MonotoneRepresentatives.lean#L76-L104

import Mathlib
import Definitions.hex_d8.hex_a0.Def_DyadicAvoidance
import Definitions.hex_5c.hex_91.Def_OAI_MeasureTheory_DyadicAvoidance_PeriodicBasic
import Definitions.hex_74.hex_80.Def_OAI_MeasureTheory_DyadicAvoidance_GridSeparation
import Definitions.hex_48.hex_d5.Def_OAI_MeasureTheory_DyadicAvoidance_FiniteTableModel
import Definitions.hex_0f.hex_2a.Def_OAI_MeasureTheory_DyadicAvoidance_OrderedRouting
import Definitions.hex_4c.hex_0b.Def_OAI_MeasureTheory_DyadicAvoidance_RoutingPath
import Definitions.hex_67.hex_1d.Def_OAI_MeasureTheory_DyadicAvoidance_CenterRouteExposure
import Definitions.hex_63.hex_75.Def_OAI_MeasureTheory_DyadicAvoidance_ExceptionalCenters
import Definitions.hex_a0.hex_a6.Def_OAI_MeasureTheory_DyadicAvoidance_CenterFailureBound
import Definitions.hex_32.hex_ba.Def_OAI_MeasureTheory_DyadicAvoidance_FirstDefault
import Definitions.hex_9e.hex_6e.Def_OAI_MeasureTheory_DyadicAvoidance_ConcreteLabelMeasures
import Definitions.hex_1d.hex_e7.Def_OAI_MeasureTheory_DyadicAvoidance_CenterFirstDefault
import Definitions.hex_da.hex_73.Def_OAI_MeasureTheory_DyadicAvoidance_RandomSetDensity
import Definitions.hex_0b.hex_38.Def_OAI_MeasureTheory_DyadicAvoidance_RoutedSetDensity
import Definitions.hex_c6.hex_c9.Def_OAI_MeasureTheory_DyadicAvoidance_RoutedExposure
import Definitions.hex_7a.hex_1f.Def_OAI_MeasureTheory_DyadicAvoidance_FirstDefaultSelection
import Definitions.hex_e2.hex_d7.Def_OAI_MeasureTheory_DyadicAvoidance_FiniteLocalPredicate
import Definitions.hex_95.hex_54.Def_OAI_MeasureTheory_DyadicAvoidance_WindowData
import Definitions.hex_50.hex_23.Def_OAI_MeasureTheory_DyadicAvoidance_WindowTableModel

open OAI OAI.Problem310
universe u_α u_ι
open scoped BigOperators

theorem OAI.Problem310.ScaleDiscretization.exists_affine_floor_representatives {ι : Type u_ι} [Fintype ι]
    (a b : ℝ) (hab : a ≤ b) (u v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ∃ R : Finset ℝ,
      (∀ t ∈ R, t ∈ Set.Icc a b) ∧
      R.card ≤ (1 + ∑ i, ⌈v i * (b - a)⌉).toNat ∧
      ∀ t ∈ Set.Icc a b, ∃ t' ∈ R,
        ∀ i, ⌊u i + v i * t'⌋ = ⌊u i + v i * t⌋ := by sorry
