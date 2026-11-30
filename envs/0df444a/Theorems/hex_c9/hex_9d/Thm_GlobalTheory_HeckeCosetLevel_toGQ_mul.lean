-- Prove2me | Theorems.hex_c9.hex_9d.Thm_GlobalTheory_HeckeCosetLevel_toGQ_mul
-- name    : GlobalTheory.HeckeCosetLevel.toGQ_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:38:57.197206+00:00
-- url     : https://prove2.me/theorems/c99dc7a6-9c9f-462e-87e2-3cc536905cd8
-- title:
--   Hecke Coset Level: to GQ mul
-- statement:
--   The Hecke Coset Level construction uses the to GQ mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeProductInvariant.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeProductInvariant.lean#L16-L22

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_ef.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeProductInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.HeckeCosetLevel

theorem GlobalTheory.HeckeCosetLevel.toGQ_mul (A B : Matrix (Fin 2) (Fin 2) ℤ) (hA : 0 < A.det) (hB : 0 < B.det) :
    toGQ (A * B) = toGQ A * toGQ B := by sorry
