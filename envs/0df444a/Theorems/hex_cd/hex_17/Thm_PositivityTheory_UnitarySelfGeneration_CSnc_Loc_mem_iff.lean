-- Prove2me | Theorems.hex_cd.hex_17.Thm_PositivityTheory_UnitarySelfGeneration_CSnc_Loc_mem_iff
-- name    : PositivityTheory.UnitarySelfGeneration.CSnc.Loc.mem_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:29:30.550911+00:00
-- url     : https://prove2.me/theorems/cd172e4f-f394-4074-bcdb-e6d25d625031
-- title:
--   Loc: mem iff
-- statement:
--   The Loc construction uses the mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/SmoothContinuousAt.lean#L108-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/SmoothContinuousAt.lean#L108-L118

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

theorem PositivityTheory.UnitarySelfGeneration.CSnc.Loc.mem_iff {x : X} {ψ : OpenPartialHomeomorph X (Fin e → ℂ)} {σ : Fin n → Option (Fin e)} {mm : Fin e → ℕ}
    (h : Loc A L s W x ψ σ mm) {y : X} (hy : y ∈ ψ.source) (k : Fin n) :
    y ∈ W k ↔ ∃ i, σ k = some i ∧ ψ y i = 0 := by sorry
