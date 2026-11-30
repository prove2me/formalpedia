-- Prove2me | Theorems.hex_8a.hex_a6.Thm_GlobalTheory_CompanionTheory_Jp_Hgt_block_form
-- name    : GlobalTheory.CompanionTheory.Jp.Hgt.block_form
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:53:27.26613+00:00
-- url     : https://prove2.me/theorems/8aa6518d-3ee0-5a5f-b67c-e1933e93ec2f
-- title:
--   Hgt: block form
-- statement:
--   The Hgt construction uses the block form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundStatement.lean#L207-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundStatement.lean#L207-L251

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_b0.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Hgt
variable {n : ℕ}
variable {L : Type} [Field L]

theorem GlobalTheory.CompanionTheory.Jp.Hgt.block_form (g κ₂ : GL (Ix n) L) (dd : GL (Fin n) L)
    (h : dd.1 * g.1.submatrix Sum.inr id = κ₂.1.submatrix Sum.inr id) :
    ∃ a b, g = pM a dd⁻¹ b * κ₂ := by sorry
