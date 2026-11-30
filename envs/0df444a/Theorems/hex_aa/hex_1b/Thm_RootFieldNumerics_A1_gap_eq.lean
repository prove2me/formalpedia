-- Prove2me | Theorems.hex_aa.hex_1b.Thm_RootFieldNumerics_A1_gap_eq
-- name    : RootFieldNumerics.A1.gap_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:38:31.349983+00:00
-- url     : https://prove2.me/theorems/aa1b4667-7876-5e96-b2fa-0dffa509db34
-- title:
--   A1: gap eq
-- statement:
--   The A1 construction uses the gap eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/RealTowerMeanSlopeCondition.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/RealTowerMeanSlopeCondition.lean#L15-L18

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_cf.hex_f2.Def_Development_WeilBound_CoreStatements_FlagImmersions_RealTowerPlurisubharmonicPotential
import Definitions.hex_26.hex_24.Def_Development_WeilBound_CoreStatements_FlagImmersions_PshSumPotentialsSmallParameter
import Definitions.hex_0f.hex_91.Def_Development_WeilBound_CoreStatements_FlagImmersions_RealTowerMeanSlopeCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.A1
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}

theorem RootFieldNumerics.A1.gap_eq (lam : Ψ × Fin N → ℝ) (p : Ψ × Fin N) :
    PB.gap lam p = lam p - if h : (p.2 : ℕ) + 1 < N then lam (p.1, ⟨(p.2 : ℕ) + 1, h⟩) else 0 := by sorry
