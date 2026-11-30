-- Prove2me | Theorems.hex_ba.hex_ba.Thm_GlobalTheory_HeckeIso_locAlg_mem
-- name    : GlobalTheory.HeckeIso.locAlg_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:54:10.424736+00:00
-- url     : https://prove2.me/theorems/baba6140-7984-5054-a9dd-66d5fbddf2f8
-- title:
--   Hecke Iso: loc Alg mem
-- statement:
--   The Hecke Iso construction uses the loc Alg mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L281-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L281-L283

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
variable {ρ : G →* Module.End ℂ V}
variable {ι : Type} (ρ : G →* Module.End ℂ V) (Gv Gc : ι → Subgroup G) (J : Subgroup G)
variable {ρ Gv Gc J}

theorem GlobalTheory.HeckeIso.locAlg_mem {A B : Subgroup G} {d : Module.End ℂ V} (hd : d ∈ locAlg ρ A B) {S : Submodule ℂ V}
    (hS : ∀ g, ∀ x ∈ S, ρ g x ∈ S) {x : V} (hx : x ∈ S) : d x ∈ S := by sorry
