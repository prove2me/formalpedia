-- Prove2me | Theorems.hex_5e.hex_d0.Thm_RootFieldNumerics_Ref_Comp_analytic_union
-- name    : RootFieldNumerics.Ref.Comp.analytic_union
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:08:47.654197+00:00
-- url     : https://prove2.me/theorems/5ed0aaa8-3f26-51f2-a6b8-c0de4ab6daba
-- title:
--   Comp: analytic union
-- statement:
--   The Comp construction uses the analytic union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/InteriorUnionEmpty.lean#L12-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/InteriorUnionEmpty.lean#L12-L44

import Mathlib
import Definitions.hex_29.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionCompatiblePullback
import Definitions.hex_8d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsMultiHomogIdealMap
import Definitions.hex_df.hex_79.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Degree
import Definitions.hex_56.hex_b7.Def_Development_WeilBound_CoreStatements_FlagImmersions_InteriorUnionEmpty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Ref RootFieldNumerics.Ref.Comp
open ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.PB Topology Filter

theorem RootFieldNumerics.Ref.Comp.analytic_union {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X} {S T : Set X}
    (hS : A.IsAnalyticSubset S) (hT : A.IsAnalyticSubset T) : A.IsAnalyticSubset (S ∪ T) := by sorry
