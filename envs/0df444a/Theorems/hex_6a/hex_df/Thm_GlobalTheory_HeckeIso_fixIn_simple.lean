-- Prove2me | Theorems.hex_6a.hex_df.Thm_GlobalTheory_HeckeIso_fixIn_simple
-- name    : GlobalTheory.HeckeIso.fixIn_simple
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:00:35.074728+00:00
-- url     : https://prove2.me/theorems/6adf166b-ece5-48cd-a989-f813ec5c48d0
-- title:
--   Hecke Iso: fix In simple
-- statement:
--   The Hecke Iso construction uses the fix In simple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L376-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L376-L396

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

theorem GlobalTheory.HeckeIso.fixIn_simple (H : PlaceSys Gv Gc J) (horb : ∀ x, ((fun k => ρ k x) '' (J : Set G)).Finite)
    {S : Submodule ℂ V} (hS : Irr ρ S) (Y : Submodule ℂ V) (hY : Y ≤ fixIn ρ J S)
    (hst : ∀ v, ∀ c ∈ locAlg ρ (Gv v) (Gc v) ⊓ fixAlg ρ J, ∀ x ∈ Y, c x ∈ Y) : Y = ⊥ ∨ Y = fixIn ρ J S := by sorry
