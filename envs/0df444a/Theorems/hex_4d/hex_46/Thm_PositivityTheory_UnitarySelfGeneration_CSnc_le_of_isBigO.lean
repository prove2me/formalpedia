-- Prove2me | Theorems.hex_4d.hex_46.Thm_PositivityTheory_UnitarySelfGeneration_CSnc_le_of_isBigO
-- name    : PositivityTheory.UnitarySelfGeneration.CSnc.le_of_isBigO
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:08:58.133733+00:00
-- url     : https://prove2.me/theorems/4d46bc36-7ddb-5212-b591-cbd7d837733d
-- title:
--   CSnc: le of is Big O
-- statement:
--   The CSnc construction uses the le of is Big O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/SmoothContinuousAt.lean#L140-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/SmoothContinuousAt.lean#L140-L157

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

theorem PositivityTheory.UnitarySelfGeneration.CSnc.le_of_isBigO (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) {y : X} (hy : y ∈ ψ.source) {i : Fin e}
    (hi : ψ y i = 0) {a b : ℕ} (h : (fun w => ψ w i ^ a) =O[𝓝 y] fun w => ψ w i ^ b) : b ≤ a := by sorry
