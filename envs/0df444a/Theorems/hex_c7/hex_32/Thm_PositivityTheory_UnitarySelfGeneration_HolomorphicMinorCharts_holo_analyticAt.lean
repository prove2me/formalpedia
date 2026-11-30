-- Prove2me | Theorems.hex_c7.hex_32.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_holo_analyticAt
-- name    : PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.holo_analyticAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:12:55.636539+00:00
-- url     : https://prove2.me/theorems/c7324e3c-b381-459e-883e-2b12fde16150
-- title:
--   Holomorphic Minor Charts: holo analytic At
-- statement:
--   The Holomorphic Minor Charts construction uses the holo analytic At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ContinuousAtOfClosedRel.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ContinuousAtOfClosedRel.lean#L12-L14

import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M Filter Topology Set
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.holo_analyticAt {A : FinHolAtlas e X} {U : Set X} {g : X → ℂ} (hg : A.HoloOn U g) (j : Fin A.n) {x : X}
    (hj : x ∈ (A.chart j).source) (hx : x ∈ U) : AnalyticAt ℂ (g ∘ (A.chart j).symm) (A.chart j x) := by sorry
