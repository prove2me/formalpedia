-- Prove2me | Theorems.hex_90.hex_07.Thm_PositivityTheory_UnitarySelfGeneration_CSnc_prod_opt
-- name    : PositivityTheory.UnitarySelfGeneration.CSnc.prod_opt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:59:05.738291+00:00
-- url     : https://prove2.me/theorems/9007d24a-4c80-5de6-8a74-844e76b26403
-- title:
--   CSnc: prod opt
-- statement:
--   The CSnc construction uses the prod opt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/SmoothContinuousAt.lean#L237-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/SmoothContinuousAt.lean#L237-L253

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

theorem PositivityTheory.UnitarySelfGeneration.CSnc.prod_opt {σ : Fin n → Option (Fin e)} (hσ : ∀ k k' i, σ k = some i → σ k' = some i → k = k')
    (f : Fin e → ℂ) (hf : ∀ i, f i ≠ 1 → ∃ k, σ k = some i) : ∏ k, (σ k).elim 1 f = ∏ i, f i := by sorry
