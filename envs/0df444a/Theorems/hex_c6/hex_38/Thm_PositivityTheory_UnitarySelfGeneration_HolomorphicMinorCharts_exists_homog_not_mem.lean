-- Prove2me | Theorems.hex_c6.hex_38.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_exists_homog_not_mem
-- name    : PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.exists_homog_not_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:24:15.064411+00:00
-- url     : https://prove2.me/theorems/c638ebb3-757b-4ac1-bc3e-31fcacce622d
-- title:
--   Holomorphic Minor Charts: exists homog not mem
-- statement:
--   The Holomorphic Minor Charts construction uses the exists homog not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/IsOpenHoloPreimage.lean#L103-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/IsOpenHoloPreimage.lean#L103-L109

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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.exists_homog_not_mem {P J : Ideal (MRing ι)} (hJ : IsMultiHomogIdeal J) (h : ¬ J ≤ P) :
    ∃ f a, f ∈ J ∧ f ∉ P ∧ IsMultiHomog f a := by sorry
