-- Prove2me | Theorems.hex_49.hex_4b.Thm_GlobalTheory_HeckeIso_eq_zero_of_avg
-- name    : GlobalTheory.HeckeIso.eq_zero_of_avg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:54:19.333491+00:00
-- url     : https://prove2.me/theorems/494bb0de-4e32-4606-984e-d7420ad07e3f
-- title:
--   Hecke Iso: eq zero of avg
-- statement:
--   The Hecke Iso construction uses the eq zero of avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L398-L413
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L398-L413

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

theorem GlobalTheory.HeckeIso.eq_zero_of_avg {P : Module.End ℂ V} (hP : IsAvg ρ J P) {S : Submodule ℂ V} (hS : Irr ρ S)
    (n : fixIn ρ J S ≠ ⊥) {u : V} (hu : u ∈ S) (h0 : ∀ g, P (ρ g u) = 0) : u = 0 := by sorry
