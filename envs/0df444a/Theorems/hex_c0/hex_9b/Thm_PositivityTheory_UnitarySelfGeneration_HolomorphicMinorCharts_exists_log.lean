-- Prove2me | Theorems.hex_c0.hex_9b.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_exists_log
-- name    : PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.exists_log
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:43:33.316726+00:00
-- url     : https://prove2.me/theorems/c09bd1a7-19d6-4d02-ad51-4284a4c3c55c
-- title:
--   Holomorphic Minor Charts: exists log
-- statement:
--   The Holomorphic Minor Charts construction uses the exists log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/IsOpenHoloPreimage.lean#L42-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/IsOpenHoloPreimage.lean#L42-L52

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

theorem PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.exists_log {A : FinHolAtlas e X} {N : Set X} (hN : IsOpen N) {q : X → ℂ} (hq : A.HoloOn N q) {x : X}
    (hx : x ∈ N) (h0 : q x ≠ 0) : ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ N ∧ ∃ G : X → ℂ, A.HoloOn W G ∧
      ∀ y ∈ W, Real.log ‖q y‖ = (G y).re := by sorry
