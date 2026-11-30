-- Prove2me | Theorems.hex_d1.hex_e0.Thm_GlobalTheory_HeckeIso_stable_all
-- name    : GlobalTheory.HeckeIso.stable_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:47:46.723271+00:00
-- url     : https://prove2.me/theorems/d1e03258-bc7b-4e3d-9eea-dbb166795438
-- title:
--   Hecke Iso: stable all
-- statement:
--   The Hecke Iso construction uses the stable all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L346-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L346-L374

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

theorem GlobalTheory.HeckeIso.stable_all (H : PlaceSys Gv Gc J) (horb : ∀ x, ((fun k => ρ k x) '' (J : Set G)).Finite)
    {P : Module.End ℂ V} (hP : IsAvg ρ J P) (X : Submodule ℂ (V × V))
    (hXf : ∀ z ∈ X, (∀ k ∈ J, ρ k z.1 = z.1) ∧ ∀ k ∈ J, ρ k z.2 = z.2)
    (hX : ∀ v, ∀ c ∈ locAlg ρ (Gv v) (Gc v) ⊓ fixAlg ρ J, ∀ z ∈ X, (c z.1, c z.2) ∈ X) (g : G) :
    ∀ z ∈ X, (P (ρ g z.1), P (ρ g z.2)) ∈ X := by sorry
