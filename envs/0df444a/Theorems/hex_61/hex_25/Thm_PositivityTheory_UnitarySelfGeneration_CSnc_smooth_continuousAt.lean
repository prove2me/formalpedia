-- Prove2me | Theorems.hex_61.hex_25.Thm_PositivityTheory_UnitarySelfGeneration_CSnc_smooth_continuousAt
-- name    : PositivityTheory.UnitarySelfGeneration.CSnc.smooth_continuousAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:40:50.761577+00:00
-- url     : https://prove2.me/theorems/6125e84e-8752-5925-8591-47bb6273615c
-- title:
--   CSnc: smooth continuous At
-- statement:
--   The CSnc construction uses the smooth continuous At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/SmoothContinuousAt.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/SmoothContinuousAt.lean#L11-L17

import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
import Definitions.hex_e5.hex_55.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GMonomial
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_b3.hex_a9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_SmoothContinuousAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.CSnc
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology Set Asymptotics HolomorphicMinorCharts
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem PositivityTheory.UnitarySelfGeneration.CSnc.smooth_continuousAt {A : FinHolAtlas e X} {U : Set X} (hU : IsOpen U) {g : X → ℝ} (hg : A.SmoothOn U g)
    {x : X} (hx : x ∈ U) : ContinuousAt g x := by sorry
