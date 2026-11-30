-- Prove2me | Theorems.hex_d6.hex_9c.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_isClosed_minors
-- name    : PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.isClosed_minors
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:43:21.204132+00:00
-- url     : https://prove2.me/theorems/d69c75e8-353a-4957-b2e4-f7e0d1dae8f9
-- title:
--   Holomorphic Minor Charts: is Closed minors
-- statement:
--   The Holomorphic Minor Charts construction uses the is Closed minors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ContinuousAtOfClosedRel.lean#L147-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ContinuousAtOfClosedRel.lean#L147-L165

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
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.isClosed_minors {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {U : X → Set X}
    {lam : X → X → (Σ k, ι k) → ℂ} {V : Y → Set Y} {mu : Y → Y → (Σ k, ι k) → ℂ}
    (hU : ∀ x, IsOpen (U x) ∧ x ∈ U x) (hl : ∀ x p, ContinuousAt (fun y => lam x y p) x)
    (hlc : ∀ x x', ∀ w ∈ U x ∩ U x', SameOrbit (lam x w) (lam x' w))
    (hV : ∀ x, IsOpen (V x) ∧ x ∈ V x) (hm : ∀ x p, ContinuousAt (fun y => mu x y p) x)
    (hmc : ∀ x x', ∀ w ∈ V x ∩ V x', SameOrbit (mu x w) (mu x' w)) :
    IsClosed {q : X × Y | Minors (lam q.1 q.1) (mu q.2 q.2)} := by sorry
