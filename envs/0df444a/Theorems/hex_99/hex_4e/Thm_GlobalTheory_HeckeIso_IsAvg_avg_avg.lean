-- Prove2me | Theorems.hex_99.hex_4e.Thm_GlobalTheory_HeckeIso_IsAvg_avg_avg
-- name    : GlobalTheory.HeckeIso.IsAvg.avg_avg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:53:56.790868+00:00
-- url     : https://prove2.me/theorems/994e240c-67ec-5fef-b3eb-331af2d7157d
-- title:
--   Is Avg: avg avg
-- statement:
--   The Is Avg construction uses the avg avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L139-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L139-L147

import Mathlib
import Definitions.hex_e8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GraphOfFixedGraph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeIso
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable {ρ : G →* Module.End ℂ V} {K : Subgroup G} {P : Module.End ℂ V}

theorem GlobalTheory.HeckeIso.IsAvg.avg_avg (h : IsAvg ρ K P) {K' : Subgroup G} {P' : Module.End ℂ V} (h' : IsAvg ρ K' P')
    (hle : K' ≤ K) (x : V) : P (P' x) = P x := by sorry
