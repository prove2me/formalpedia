-- Prove2me | Theorems.hex_86.hex_80.Thm_GlobalTheory_HeckeIso_sup_stab
-- name    : GlobalTheory.HeckeIso.sup_stab
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:53:50.181335+00:00
-- url     : https://prove2.me/theorems/86806ea9-11c6-58cc-b982-9d56d0b70eae
-- title:
--   Hecke Iso: sup stab
-- statement:
--   The Hecke Iso construction uses the sup stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L491-L495
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GraphOfFixedGraph.lean#L491-L495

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

theorem GlobalTheory.HeckeIso.sup_stab {S₁ S₂ : Submodule ℂ V} (h₁ : Irr ρ S₁) (h₂ : Irr ρ S₂) : ∀ g, ∀ x ∈ S₁ ⊔ S₂, ρ g x ∈ S₁ ⊔ S₂ := by sorry
