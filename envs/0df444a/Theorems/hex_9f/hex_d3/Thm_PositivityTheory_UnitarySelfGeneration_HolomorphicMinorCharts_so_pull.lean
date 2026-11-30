-- Prove2me | Theorems.hex_9f.hex_d3.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_so_pull
-- name    : PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.so_pull
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:24:22.410492+00:00
-- url     : https://prove2.me/theorems/9fd30e9b-c14d-4af4-8f17-5aac1be6c488
-- title:
--   Holomorphic Minor Charts: so pull
-- statement:
--   The Holomorphic Minor Charts construction uses the so pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/IsOpenHoloPreimage.lean#L113-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/IsOpenHoloPreimage.lean#L113-L116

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
variable {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]

theorem PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.so_pull {κ : K → K'} {v : (Σ k, ι k) → Σ k, ι' k} (hv : IsBlockMap κ v) {z z' : (Σ k, ι' k) → ℂ}
    (h : SameOrbit z z') : SameOrbit (fun p => z (v p)) fun p => z' (v p) := by sorry
