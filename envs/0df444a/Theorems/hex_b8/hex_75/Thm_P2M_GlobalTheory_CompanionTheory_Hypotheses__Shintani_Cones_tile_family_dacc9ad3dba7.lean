-- Prove2me | Theorems.hex_b8.hex_75.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_tile_family_dacc9ad3dba7
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_tile_family_dacc9ad3dba7
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:13:43.03653+00:00
-- url     : https://prove2.me/theorems/b875240f-5769-4bb4-bb28-69ed584e73ca
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Cones tile family dacc9ad3dba7: P2 M Global Theory Companion Theory Hypotheses  Shintani Cones tile family dacc9ad3dba7
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Cones tile family dacc9ad3dba7 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Cones tile family dacc9ad3dba7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ShintaniConeDecomposition.lean#L40-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ShintaniConeDecomposition.lean#L40-L99

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_bb.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ShintaniConeDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_tile_family_dacc9ad3dba7 {F : Type} [Field F] [NumberField F] (P : Set F) (Q : Set F → Prop) (C : Set F) (h : Tile P Q C) :
    (0 : F) ∉ C →
    ∃ (ι : Type) (_ : Fintype ι) (r : ι → ℕ) (v : ∀ c, Fin (r c) → F), (∀ c, 0 < r c) ∧
      (∀ c, LinearIndependent ℚ (v c)) ∧ (∀ c i, v c i ∈ P) ∧ (∀ c, openCone (v c) ⊆ C) ∧
      ∀ x ∈ C, ∃! c, x ∈ openCone (v c) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Cones».«tile_family» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_tile_family_dacc9ad3dba7
