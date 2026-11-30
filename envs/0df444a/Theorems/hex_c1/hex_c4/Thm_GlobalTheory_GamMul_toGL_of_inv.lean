-- Prove2me | Theorems.hex_c1.hex_c4.Thm_GlobalTheory_GamMul_toGL_of_inv
-- name    : GlobalTheory.GamMul.toGL_of_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:05:56.816204+00:00
-- url     : https://prove2.me/theorems/c1c4ee19-9937-59ca-91db-0ca7c488c2a7
-- title:
--   Gam Mul: to GL of inv
-- statement:
--   The Gam Mul construction uses the to GL of inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockMatrixValuesUnipotentDiagonal.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockMatrixValuesUnipotentDiagonal.lean#L10-L15

import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PutMulPut
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PutLinPack
import Definitions.hex_f9.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixValuesUnipotentDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
open GlobalTheory GlobalTheory.GamMul

theorem GlobalTheory.GamMul.toGL_of_inv {R : Type} [CommRing R] {n : ℕ} (M N : Matrix (Fin n) (Fin n) R) (h₁ : M * N = 1)
    (h₂ : N * M = 1) : toGL M = ⟨M, N, h₁, h₂⟩ := by sorry
