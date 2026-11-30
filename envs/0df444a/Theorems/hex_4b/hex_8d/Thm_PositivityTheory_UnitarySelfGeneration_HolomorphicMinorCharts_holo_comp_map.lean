-- Prove2me | Theorems.hex_4b.hex_8d.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_holo_comp_map
-- name    : PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.holo_comp_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:24:13.558381+00:00
-- url     : https://prove2.me/theorems/4b8d9893-3dc7-4445-9ec0-e1b2a7cef141
-- title:
--   Holomorphic Minor Charts: holo comp map
-- statement:
--   The Holomorphic Minor Charts construction uses the holo comp map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/IsOpenHoloPreimage.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/IsOpenHoloPreimage.lean#L30-L33

import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
import Definitions.hex_a2.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedC
import Definitions.hex_69.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_IsFieldIntersection
import Definitions.hex_51.hex_b2.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_IsOpenHoloPreimage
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
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap)
set_option linter.unusedSectionVars false
variable {e e' : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.holo_comp_map {A : FinHolAtlas e X} {B : FinHolAtlas e' Y} {ρ : Y → X} (h : HoloMap B A ρ) {V : Set X}
    {g : X → ℂ} (hg : A.HoloOn V g) : B.HoloOn (ρ ⁻¹' V) fun y => g (ρ y) := by sorry
