-- Prove2me | Theorems.hex_70.hex_f3.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_analyticAt_factor
-- name    : PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.analyticAt_factor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:43:02.851823+00:00
-- url     : https://prove2.me/theorems/70f3565c-9c7f-4802-b608-c46968ee722a
-- title:
--   Holomorphic Minor Charts: analytic At factor
-- statement:
--   The Holomorphic Minor Charts construction uses the analytic At factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ContinuousAtOfClosedRel.lean#L173-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ContinuousAtOfClosedRel.lean#L173-L206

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

theorem PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.analyticAt_factor {e e' : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : FinHolAtlas e X} {B : FinHolAtlas e' Y} {U : Set X} {lam : X → (Σ k, ι k) → ℂ} {V : Set Y}
    {mu : Y → (Σ k, ι k) → ℂ} {π : Y → X} {y : Y} (hl : ∀ p, A.HoloOn U fun x => lam x p) (hU : π y ∈ U)
    (hm : ∀ p, B.HoloOn V fun x => mu x p) (hV : y ∈ V) (hπ : ContinuousAt π y)
    (hnz : ∀ k, ∃ i, lam (π y) ⟨k, i⟩ ≠ 0)
    (himm : ∀ p : (k : K) → ι k, (∀ k, lam (π y) ⟨k, p k⟩ ≠ 0) → ∀ j, π y ∈ (A.chart j).source →
      (fderiv ℂ (fun w => affCoord p (lam ((A.chart j).symm w))) (A.chart j (π y))).ker = ⊥)
    (hso : ∀ᶠ w in 𝓝 y, SameOrbit (lam (π w)) (mu w)) (j : Fin B.n) (k : Fin A.n)
    (hj : y ∈ (B.chart j).source) (hk : π y ∈ (A.chart k).source) :
    AnalyticAt ℂ (A.chart k ∘ π ∘ (B.chart j).symm) (B.chart j y) := by sorry
