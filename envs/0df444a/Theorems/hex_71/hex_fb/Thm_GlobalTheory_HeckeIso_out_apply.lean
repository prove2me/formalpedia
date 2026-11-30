-- Prove2me | Theorems.hex_71.hex_fb.Thm_GlobalTheory_HeckeIso_out_apply
-- name    : GlobalTheory.HeckeIso.out_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:47:40.929021+00:00
-- url     : https://prove2.me/theorems/71fbe0fa-4bb0-412d-a44b-6c90f8284db3
-- title:
--   Hecke Iso: out apply
-- statement:
--   The Hecke Iso construction uses the out apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L18-L21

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

theorem GlobalTheory.HeckeIso.out_apply (ρ : G →* Module.End ℂ V) (N : Subgroup G) {x : V} (hx : ∀ s ∈ N, ρ s x = x) (g : G) :
    ρ (g : G ⧸ N).out x = ρ g x := by sorry
