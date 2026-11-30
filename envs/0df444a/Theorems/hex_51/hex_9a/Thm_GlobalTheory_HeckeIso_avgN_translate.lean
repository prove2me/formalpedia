-- Prove2me | Theorems.hex_51.hex_9a.Thm_GlobalTheory_HeckeIso_avgN_translate
-- name    : GlobalTheory.HeckeIso.avgN_translate
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:47:49.932127+00:00
-- url     : https://prove2.me/theorems/519ad954-a1f5-4e9f-b0d2-c01d4f75fac1
-- title:
--   Hecke Iso: avg N translate
-- statement:
--   The Hecke Iso construction uses the avg N translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L41-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L41-L50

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

theorem GlobalTheory.HeckeIso.avgN_translate (ρ : G →* Module.End ℂ V) (N : Subgroup G) [Fintype (G ⧸ N)] [N.Normal] {x : V}
    (hx : ∀ s ∈ N, ρ s x = x) (k : G) : avgN ρ N (ρ k x) = avgN ρ N x := by sorry
