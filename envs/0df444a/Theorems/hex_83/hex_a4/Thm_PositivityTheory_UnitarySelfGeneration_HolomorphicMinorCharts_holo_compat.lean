-- Prove2me | Theorems.hex_83.hex_a4.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_holo_compat
-- name    : PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.holo_compat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:23:29.376941+00:00
-- url     : https://prove2.me/theorems/83a40979-e019-4814-ac2e-19d18ab999a4
-- title:
--   Holomorphic Minor Charts: holo compat
-- statement:
--   The Holomorphic Minor Charts construction uses the holo compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ContinuousAtOfClosedRel.lean#L26-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ContinuousAtOfClosedRel.lean#L26-L35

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

theorem PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.holo_compat {A : FinHolAtlas e X} {ψ : OpenPartialHomeomorph X (Fin e → ℂ)} (hψ : IsCompatChart A ψ)
    {U : Set X} {g : X → ℂ} (hg : A.HoloOn U g) {v : Fin e → ℂ} (hv : v ∈ ψ.target) (hU : ψ.symm v ∈ U) :
    AnalyticAt ℂ (g ∘ ψ.symm) v := by sorry
