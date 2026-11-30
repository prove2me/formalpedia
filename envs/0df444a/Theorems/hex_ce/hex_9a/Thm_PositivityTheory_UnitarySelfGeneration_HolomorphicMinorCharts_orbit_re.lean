-- Prove2me | Theorems.hex_ce.hex_9a.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_orbit_re
-- name    : PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.orbit_re
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:26.819875+00:00
-- url     : https://prove2.me/theorems/ce9a129a-e725-5eb8-83b3-b1adb61c5d1b
-- title:
--   Holomorphic Minor Charts: orbit re
-- statement:
--   The Holomorphic Minor Charts construction uses the orbit re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/IsOpenHoloPreimage.lean#L65-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/IsOpenHoloPreimage.lean#L65-L88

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

theorem PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.orbit_re {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X} (L : HermLine ι) {N : Set X}
    (hN : IsOpen N) {lam mu : X → (Σ k, ι k) → ℂ} (hl : ∀ p, A.HoloOn N fun y => lam y p)
    (hm : ∀ p, A.HoloOn N fun y => mu y p) (hnz : ∀ y ∈ N, ∀ k, ∃ i, mu y ⟨k, i⟩ ≠ 0)
    (hso : ∀ y ∈ N, SameOrbit (lam y) (mu y)) {x : X} (hx : x ∈ N) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ N ∧ ∃ G : X → ℂ, A.HoloOn W G ∧
      ∀ y ∈ W, Real.log (L.h (lam y)) - Real.log (L.h (mu y)) = (G y).re := by sorry
