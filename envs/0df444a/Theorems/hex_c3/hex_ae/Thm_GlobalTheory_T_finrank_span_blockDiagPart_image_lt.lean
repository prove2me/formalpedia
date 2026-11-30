-- Prove2me | Theorems.hex_c3.hex_ae.Thm_GlobalTheory_T_finrank_span_blockDiagPart_image_lt
-- name    : GlobalTheory.T.finrank_span_blockDiagPart_image_lt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T17:34:28.847438+00:00
-- url     : https://prove2.me/theorems/c3ae0820-c9c1-4366-8075-98ea98c922e4
-- title:
--   T: finrank span block Diag Part image lt
-- statement:
--   The T construction uses the finrank span block Diag Part image lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/FinrankSpanBlockDiagPartImageLtStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/FinrankSpanBlockDiagPartImageLtStatement.lean#L7-L8

import Mathlib
import Definitions.hex_27.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinrankSpanBlockDiagPartImageLt
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_a2.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinrankSpanBlockDiagPartImageLtStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finrank_span_blockDiagPart_image_lt : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)) (e : Matrix ι ι ℚ) (a : Matrix ι ι ℂ), a ∈ Submodule.span ℂ Γ → a ≠ 0 → blk e a = 0 → Module.finrank ℂ (Submodule.span ℂ (blk e '' Γ)) < Module.finrank ℂ (Submodule.span ℂ Γ) := by sorry
