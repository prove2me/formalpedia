-- Prove2me | Theorems.hex_ae.hex_01.Thm_OAI_Problem310_ScaleDiscretization_exists_unit_affine_floor_representatives
-- name    : OAI.Problem310.ScaleDiscretization.exists_unit_affine_floor_representatives
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-16T04:35:10.14296+00:00
-- url     : https://prove2.me/theorems/ae011994-aefe-4cc3-84ba-3eb370b35dc2
-- title:
--   Common representatives in $[1,2]$ for floors of affine functions with slopes at most $D$
-- statement:
--   Let $\iota$ be a finite index set with $|\iota|$ elements, let $D\in\mathbb{N}$, and let $u_i,v_i\in\mathbb{R}$ for $i\in\iota$ satisfy $0\le v_i\le D$ for every $i$.
--
--   **Theorem.** There is a finite set $R\subseteq[1,2]$ with $|R|\le 1+|\iota|\,D$ such that
--
--   $$\forall\,t\in[1,2]\ \ \exists\,t'\in R\ \ \forall\,i\in\iota:\qquad \lfloor u_i+v_it'\rfloor=\lfloor u_i+v_it\rfloor .$$
--
--   This is the normalized form of the affine representative bound: on the scale interval $[1,2]$ a uniform slope bound $D$ gives a natural-number cardinality bound that is linear in the number of functions. It is used with $D$ a power of two to discretize the dilation parameter $t$ of points of the form $x+t\,2^{-n}$.
--
--   **Formalization Note** $|\iota|$ is `Fintype.card ι`, the interval is `Set.Icc (1 : ℝ) 2`, and in the hypothesis $v_i\le D$ the natural number $D$ is cast to a real number.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/MeasureTheory/DyadicAvoidance/MonotoneRepresentatives.lean#L106-L128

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

theorem OAI.Problem310.ScaleDiscretization.exists_unit_affine_floor_representatives {ι : Type u_ι} [Fintype ι]
    (u v : ι → ℝ) (D : ℕ) (hv : ∀ i, 0 ≤ v i) (hD : ∀ i, v i ≤ (D : ℝ)) :
    ∃ R : Finset ℝ,
      (∀ t ∈ R, t ∈ Set.Icc (1 : ℝ) 2) ∧
      R.card ≤ 1 + Fintype.card ι * D ∧
      ∀ t ∈ Set.Icc (1 : ℝ) 2, ∃ t' ∈ R,
        ∀ i, ⌊u i + v i * t'⌋ = ⌊u i + v i * t⌋ := by sorry
