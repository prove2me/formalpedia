-- Prove2me | Theorems.hex_8d.hex_5b.Thm_GlobalTheory_CommRepBlocks_coeff_mem_of_blocks
-- name    : GlobalTheory.CommRepBlocks.coeff_mem_of_blocks
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:02:46.707826+00:00
-- url     : https://prove2.me/theorems/8d5be4ac-d388-497f-b6fa-c6d434c8f8b7
-- title:
--   Comm Rep Blocks: coeff mem of blocks
-- statement:
--   The Comm Rep Blocks construction uses the coeff mem of blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentMatrixCoefficientsMem.lean#L113-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentMatrixCoefficientsMem.lean#L113-L136

import Mathlib
import Definitions.hex_d1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMatrixCoefficientsMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CommRepBlocks
open Module Matrix
variable {G : Type} [CommGroup G] [TopologicalSpace G] (H : Set G) (S : Submodule ℂ (G → ℂ))

theorem GlobalTheory.CommRepBlocks.coeff_mem_of_blocks : ∀ (G : Type) [CommGroup G] [TopologicalSpace G] (H : Set G)
    (S : Submodule ℂ (G → ℂ)), (∀ (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (χ : G → ℂ),
      (∀ s, IsNilpotent (ρ s - χ s • (1 : Matrix (Fin d) (Fin d) ℂ))) → (∀ γ ∈ H, ρ γ = 1) →
      (∀ i j, Continuous fun s => ρ s i j) → ∀ i j, (fun s => ρ s i j) ∈ S) →
    ∀ (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) ℂ), (∀ γ ∈ H, ρ γ = 1) →
      (∀ i j, Continuous fun s => ρ s i j) → ∀ i j, (fun s => ρ s i j) ∈ S := by sorry
