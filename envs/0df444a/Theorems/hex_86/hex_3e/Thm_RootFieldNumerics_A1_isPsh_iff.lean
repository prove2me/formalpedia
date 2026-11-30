-- Prove2me | Theorems.hex_86.hex_3e.Thm_RootFieldNumerics_A1_isPsh_iff
-- name    : RootFieldNumerics.A1.isPsh_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:58:58.957254+00:00
-- url     : https://prove2.me/theorems/863e5680-0547-54c0-8717-7538b4f3bbd8
-- title:
--   A1: is Psh iff
-- statement:
--   The A1 construction uses the is Psh iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/IsPotentialSumPot.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/IsPotentialSumPot.lean#L47-L51

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_56.hex_8e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftB
import Definitions.hex_4d.hex_34.Def_Development_WeilBound_CoreStatements_FlagImmersions_IsPotentialSumPot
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
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M Filter Topology GlobalTheory.CompanionTheory.Ar.PB
open scoped ContDiff
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem RootFieldNumerics.A1.isPsh_iff {A : FinHolAtlas e X} {P : LocPot X} (hP : IsPotential A P) :
    IsPsh A P ↔ ∀ j, ∀ y ∈ (A.chart j).target, ∀ w, 0 ≤ dl A P j y w := by sorry
