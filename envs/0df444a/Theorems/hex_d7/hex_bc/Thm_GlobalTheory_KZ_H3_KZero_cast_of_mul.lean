-- Prove2me | Theorems.hex_d7.hex_bc.Thm_GlobalTheory_KZ_H3_KZero_cast_of_mul
-- name    : GlobalTheory.KZ.H3.KZero.cast_of_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:34:14.307843+00:00
-- url     : https://prove2.me/theorems/d7bc477c-2f31-5815-ae5b-c18811275e48
-- title:
--   KZero: cast of mul
-- statement:
--   The KZero construction uses the cast of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerClassEvalEqZeroOfVanishingOnCongruence.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerClassEvalEqZeroOfVanishingOnCongruence.lean#L29-L31

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_d6.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerClassEvalEqZeroOfVanishingOnCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.H3 GlobalTheory.KZ.H3.KZero

theorem GlobalTheory.KZ.H3.KZero.cast_of_mul {M M' : ℕ} {x : ℤ} {y : ℤ} (h : (x : ZMod (M * M')) = y) : (x : ZMod M) = y := by sorry
