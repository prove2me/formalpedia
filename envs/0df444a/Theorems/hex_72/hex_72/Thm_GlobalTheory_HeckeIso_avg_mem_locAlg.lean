-- Prove2me | Theorems.hex_72.hex_72.Thm_GlobalTheory_HeckeIso_avg_mem_locAlg
-- name    : GlobalTheory.HeckeIso.avg_mem_locAlg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:47:04.748361+00:00
-- url     : https://prove2.me/theorems/7272ebb5-bcd1-4c88-bf09-dc74aca41114
-- title:
--   Hecke Iso: avg mem loc Alg
-- statement:
--   The Hecke Iso construction uses the avg mem loc Alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L297-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L297-L300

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

theorem GlobalTheory.HeckeIso.avg_mem_locAlg {A B K : Subgroup G} (hc : ∀ x ∈ A, ∀ y ∈ B, x * y = y * x) (hK : K ≤ A)
    {P : Module.End ℂ V} (hP : IsAvg ρ K P) : P ∈ locAlg ρ A B := by sorry
