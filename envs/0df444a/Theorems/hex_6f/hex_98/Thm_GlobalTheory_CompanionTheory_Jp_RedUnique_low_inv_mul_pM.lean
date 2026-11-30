-- Prove2me | Theorems.hex_6f.hex_98.Thm_GlobalTheory_CompanionTheory_Jp_RedUnique_low_inv_mul_pM
-- name    : GlobalTheory.CompanionTheory.Jp.RedUnique.low_inv_mul_pM
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:54:28.665096+00:00
-- url     : https://prove2.me/theorems/6f987d3f-f748-5134-aab8-c7db9064538e
-- title:
--   Red Unique: low inv mul p M
-- statement:
--   The Red Unique construction uses the low inv mul p M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReductionUniqueUpToParabolic.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReductionUniqueUpToParabolic.lean#L22-L29

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e4.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReductionUniqueUpToParabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Jp
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.RedUnique

theorem GlobalTheory.CompanionTheory.Jp.RedUnique.low_inv_mul_pM {R : Type} [CommRing R] {n : ℕ} (a₁ d₁ a₂ d₂ : GL (Fin n) R)
    (b₁ b₂ : Matrix (Fin n) (Fin n) R) :
    (((pM a₂ d₂ b₂)⁻¹ * pM a₁ d₁ b₁ : GL (Ix n) R)).1.toBlocks₂₁ = 0 := by sorry
