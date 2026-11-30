-- Prove2me | Theorems.hex_67.hex_83.Thm_GlobalTheory_HeckeIso_IsGraph_swap
-- name    : GlobalTheory.HeckeIso.IsGraph.swap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:00:52.272801+00:00
-- url     : https://prove2.me/theorems/6783eea9-7408-5e66-8cad-cef12afd63ec
-- title:
--   Is Graph: swap
-- statement:
--   The Is Graph construction uses the swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L165-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L165-L174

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

theorem GlobalTheory.HeckeIso.IsGraph.swap {H : Subgroup G} {S₁ S₂ : Submodule ℂ V} {X : Submodule ℂ (V × V)} (h : IsGraph ρ H S₁ S₂ X) :
    IsGraph ρ H S₂ S₁ (X.comap (LinearEquiv.prodComm ℂ V V).toLinearMap) := by sorry
