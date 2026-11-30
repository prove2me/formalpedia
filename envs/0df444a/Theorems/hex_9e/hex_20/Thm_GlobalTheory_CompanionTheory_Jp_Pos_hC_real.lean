-- Prove2me | Theorems.hex_9e.hex_20.Thm_GlobalTheory_CompanionTheory_Jp_Pos_hC_real
-- name    : GlobalTheory.CompanionTheory.Jp.Pos.hC_real
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:54:19.447153+00:00
-- url     : https://prove2.me/theorems/9e20ce11-586b-5216-bab7-9eab1f9d3a72
-- title:
--   Pos: h C real
-- statement:
--   The Pos construction uses the h C real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositivityStatement.lean#L348-L375
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositivityStatement.lean#L348-L375

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_bd.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositivityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Pos
variable {k : Type} [Field k] [Fintype k] {n : ℕ}

theorem GlobalTheory.CompanionTheory.Jp.Pos.hC_real (ψ₀ : AddChar k ℂ) (β : Matrix (Fin n) (Fin n) k) (r m : ℕ) (g : GL (Ix n) k) :
    ∃ x : ℝ, 0 ≤ x ∧ (starRingEnd ℂ) (hC ψ₀ β r g) * hC ψ₀ β m g = x := by sorry
