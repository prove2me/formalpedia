-- Prove2me | Theorems.hex_6a.hex_05.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_isOpen_nonvan
-- name    : PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.isOpen_nonvan
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:18.317572+00:00
-- url     : https://prove2.me/theorems/6a054c15-3619-5c51-8222-f5157582662e
-- title:
--   Holomorphic Minor Charts: is Open nonvan
-- statement:
--   The Holomorphic Minor Charts construction uses the is Open nonvan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/IsOpenHoloPreimage.lean#L96-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/IsOpenHoloPreimage.lean#L96-L101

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

theorem PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.isOpen_nonvan {P J : Ideal (MRing ι)} {e : ℕ} (R : AnLogRes P J e) {g : MRing ι} {a : K → ℕ}
    (hg : IsMultiHomog g a) : IsOpen {x | eval (R.lift x x) (map (Int.castRingHom ℂ) g) ≠ 0} := by sorry
