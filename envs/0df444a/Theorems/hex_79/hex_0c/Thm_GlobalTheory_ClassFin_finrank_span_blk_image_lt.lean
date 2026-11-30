-- Prove2me | Theorems.hex_79.hex_0c.Thm_GlobalTheory_ClassFin_finrank_span_blk_image_lt
-- name    : GlobalTheory.ClassFin.finrank_span_blk_image_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:21:47.008362+00:00
-- url     : https://prove2.me/theorems/790cb5d4-6941-4934-b3f9-95f6c5800b18
-- title:
--   Class Fin: finrank span blk image lt
-- statement:
--   The Class Fin construction uses the finrank span blk image lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/FinrankSpanBlockDiagPartImageLt.lean#L8-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/FinrankSpanBlockDiagPartImageLt.lean#L8-L38

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_27.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinrankSpanBlockDiagPartImageLt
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
open GlobalTheory GlobalTheory.ClassFin

theorem GlobalTheory.ClassFin.finrank_span_blk_image_lt :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)) (e : Matrix ι ι ℚ) (a : Matrix ι ι ℂ), a ∈ Submodule.span ℂ Γ → a ≠ 0 → blk e a = 0 → Module.finrank ℂ (Submodule.span ℂ (blk e '' Γ)) < Module.finrank ℂ (Submodule.span ℂ Γ) := by sorry
