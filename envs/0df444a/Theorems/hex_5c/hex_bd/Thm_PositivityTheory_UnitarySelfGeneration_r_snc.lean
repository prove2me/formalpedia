-- Prove2me | Theorems.hex_5c.hex_bd.Thm_PositivityTheory_UnitarySelfGeneration_r_snc
-- name    : PositivityTheory.UnitarySelfGeneration.r_snc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:24:41.696404+00:00
-- url     : https://prove2.me/theorems/5cbd2424-a545-48e2-a2c4-829cd80bf3bf
-- title:
--   Unitary Self Generation: r snc
-- statement:
--   The Unitary Self Generation construction uses the r snc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/RSnc.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/RSnc.lean#L10-L12

import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_b3.hex_a9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_SmoothContinuousAt
import Definitions.hex_76.hex_0b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_RSnc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open PositivityTheory PositivityTheory.UnitarySelfGeneration

theorem PositivityTheory.UnitarySelfGeneration.r_snc : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (L₀ : LocPot X) (s₀ : X → X → ℂ) (n₀ : ℕ) (m₀ : Fin n₀ → ℕ) (W₀ : Fin n₀ → Set X) (L : LocPot X) (s : X → X → ℂ), IsSNC A L₀ s₀ m₀ W₀ → IsPotential A L → IsSection A L s → bdry s ⊆ {x | s₀ x x = 0} → (∀ x x', ∀ y ∈ L₀.U x ∩ L₀.U x', (s₀ x y = 0 ↔ s₀ x' y = 0)) → ∃ (n : ℕ) (m : Fin n → ℕ) (W : Fin n → Set X), IsSNC A L s m W := by sorry
