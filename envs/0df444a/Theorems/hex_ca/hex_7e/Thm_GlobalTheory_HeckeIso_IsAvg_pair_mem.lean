-- Prove2me | Theorems.hex_ca.hex_7e.Thm_GlobalTheory_HeckeIso_IsAvg_pair_mem
-- name    : GlobalTheory.HeckeIso.IsAvg.pair_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:54:13.219818+00:00
-- url     : https://prove2.me/theorems/ca7e82f7-43d0-4a83-95f5-fae1d0a2fbc1
-- title:
--   Is Avg: pair mem
-- statement:
--   The Is Avg construction uses the pair mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L118-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L118-L125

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

theorem GlobalTheory.HeckeIso.IsAvg.pair_mem (h : IsAvg ρ K P) (X : Submodule ℂ (V × V))
    (hX : ∀ k ∈ K, ∀ z ∈ X, (ρ k z.1, ρ k z.2) ∈ X) {z : V × V} (hz : z ∈ X) : (P z.1, P z.2) ∈ X := by sorry
