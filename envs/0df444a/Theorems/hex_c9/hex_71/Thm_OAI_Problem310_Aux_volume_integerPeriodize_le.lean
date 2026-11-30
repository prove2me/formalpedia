-- Prove2me | Theorems.hex_c9.hex_71.Thm_OAI_Problem310_Aux_volume_integerPeriodize_le
-- name    : OAI.Problem310.Aux.volume_integerPeriodize_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-16T04:59:28.408684+00:00
-- url     : https://prove2.me/theorems/c971a22b-c81f-4860-92d1-0d5fa1e2b3b0
-- title:
--   Integer periodization does not increase measure within one period
-- statement:
--   Let $\lambda$ denote Lebesgue measure on $\mathbb{R}$. For a set $U\subseteq\mathbb{R}$ define its *integer periodization*
--
--   $$U^{\mathrm{per}}=\bigcup_{k\in\mathbb{Z}}\{x\in\mathbb{R}:\ x+k\in U\},$$
--
--   the set of points that some integer translation moves into $U$; it is the smallest $1$-periodic set containing $U$.
--
--   **Theorem.** If $U\subseteq\mathbb{R}$ is a Borel set, then
--
--   $$\lambda\big(U^{\mathrm{per}}\cap[0,1]\big)\le\lambda(U).$$
--
--   Both sides take values in $[0,\infty]$; in particular $\lambda(U)$ may be infinite.
--
--   Folding a set into a single period cannot increase its measure; equality can fail because different integer translates of $U$ may overlap inside $[0,1]$. Together with outer regularity of Lebesgue measure, this estimate produces open periodic envelopes of periodic sets whose density per period is only slightly larger.
--
--   **Formalization Note** $U^{\mathrm{per}}$ is `integerPeriodize U`, $\lambda$ is `volume` with values in `ENNReal`, and measurability is `MeasurableSet U` for the Borel $\sigma$-algebra of $\mathbb{R}$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/MeasureTheory/DyadicAvoidance/PeriodicEnvelope.lean#L34-L75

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
import Definitions.hex_b8.hex_46.Def_OAI_MeasureTheory_DyadicAvoidance_StableRoutingBridge
import Definitions.hex_76.hex_61.Def_OAI_MeasureTheory_DyadicAvoidance_WindowExceptionalTransfer
import Definitions.hex_0c.hex_55.Def_OAI_MeasureTheory_DyadicAvoidance_TrialAddresses
import Definitions.hex_19.hex_0e.Def_OAI_MeasureTheory_DyadicAvoidance_WindowTrialAddresses
import Definitions.hex_03.hex_6f.Def_OAI_MeasureTheory_DyadicAvoidance_ConcreteWindowAtom
import Definitions.hex_20.hex_07.Def_OAI_MeasureTheory_DyadicAvoidance_PeriodicEnvelope

open OAI OAI.Problem310 OAI.Problem310.Aux
open Set MeasureTheory

theorem OAI.Problem310.Aux.volume_integerPeriodize_le (U : Set ℝ) (hU : MeasurableSet U) :
    volume (integerPeriodize U ∩ Icc (0 : ℝ) 1) ≤ volume U := by sorry
