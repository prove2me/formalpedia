-- Prove2me | Theorems.hex_56.hex_1f.Thm_GlobalTheory_SubrepTopBot_main
-- name    : GlobalTheory.SubrepTopBot.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:13:12.826331+00:00
-- url     : https://prove2.me/theorems/561f50e0-c68a-4a10-88c7-81084e8f2749
-- title:
--   Subrep Top Bot: main
-- statement:
--   The Subrep Top Bot construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SubrepTopToSubmodule.lean#L13-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SubrepTopToSubmodule.lean#L13-L44

import Mathlib
import Definitions.hex_f5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubrepTopToSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SubrepTopBot
open Representation

theorem GlobalTheory.SubrepTopBot.main : ∀ {G : Type} [inst : Group G] {V : Type} [inst_1 : AddCommGroup V] [inst_2 : Module ℂ V] (ρ : Representation ℂ G V), Representation.IsIrreducible ρ ↔ Nontrivial V ∧ ∀ (U : Submodule ℂ V), (∀ (g : G), ∀ v ∈ U, ((ρ : G → V →ₗ[ℂ] V) g : V → V) v ∈ U) → U = ⊥ ∨ U = ⊤ := by sorry
