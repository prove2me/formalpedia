-- Prove2me | Theorems.hex_cc.hex_ee.Thm_GlobalTheory_HeckeIso_orbit_res
-- name    : GlobalTheory.HeckeIso.orbit_res
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:54:08.757251+00:00
-- url     : https://prove2.me/theorems/cceedf28-eb1a-43ab-85e4-0c7b9dd667bc
-- title:
--   Hecke Iso: orbit res
-- statement:
--   The Hecke Iso construction uses the orbit res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L497-L501
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L497-L501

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
variable {C : Submodule ℂ V} {hC : ∀ h, ∀ x ∈ C, ρ h x ∈ C}

theorem GlobalTheory.HeckeIso.orbit_res {K : Subgroup G} (horb : ∀ x ∈ C, ((fun k => ρ k x) '' (K : Set G)).Finite) (x : C) :
    ((fun k => res ρ C hC k x) '' (K : Set G)).Finite := by sorry
