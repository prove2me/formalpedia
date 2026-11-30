-- Prove2me | Theorems.hex_6f.hex_d5.Thm_PositivityTheory_UnitarySelfGeneration_CSnc_snc_of_loc
-- name    : PositivityTheory.UnitarySelfGeneration.CSnc.snc_of_loc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:41:04.787116+00:00
-- url     : https://prove2.me/theorems/6fd50172-8b34-5519-b9d5-105b3ad66c80
-- title:
--   CSnc: snc of loc
-- statement:
--   The CSnc construction uses the snc of loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/SmoothContinuousAt.lean#L255-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/SmoothContinuousAt.lean#L255-L307

import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
import Definitions.hex_e5.hex_55.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GMonomial
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_b3.hex_a9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_SmoothContinuousAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.CSnc
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology Set Asymptotics HolomorphicMinorCharts
variable {e : ℕ} {X : Type} [TopologicalSpace X]
variable {A : FinHolAtlas e X} {L : LocPot X} {s : X → X → ℂ} {n : ℕ} {W : Fin n → Set X}

theorem PositivityTheory.UnitarySelfGeneration.CSnc.snc_of_loc [CompactSpace X] (hL : IsPotential A L) (hs : IsSection A L s)
    (hloc : ∀ x, ∃ ψ σ mm, Loc A L s W x ψ σ mm) :
    ∃ (n' : ℕ) (m : Fin n' → ℕ) (W' : Fin n' → Set X), IsSNC A L s m W' := by sorry
