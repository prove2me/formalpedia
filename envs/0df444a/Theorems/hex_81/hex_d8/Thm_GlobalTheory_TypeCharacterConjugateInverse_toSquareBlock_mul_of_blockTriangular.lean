-- Prove2me | Theorems.hex_81.hex_d8.Thm_GlobalTheory_TypeCharacterConjugateInverse_toSquareBlock_mul_of_blockTriangular
-- name    : GlobalTheory.TypeCharacterConjugateInverse.toSquareBlock_mul_of_blockTriangular
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:10:43.417538+00:00
-- url     : https://prove2.me/theorems/81d8f002-23e1-5c93-9412-8f9198e9da80
-- title:
--   Type Character Conjugate Inverse: to Square Block mul of block Triangular
-- statement:
--   The Type Character Conjugate Inverse construction uses the to Square Block mul of block Triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TypeCharacterConjugateInverse.lean#L8-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TypeCharacterConjugateInverse.lean#L8-L21

import Mathlib
import Definitions.hex_8e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenCuspidalCharacterCoxeterTorusInvEqAtInverseStatement
import Definitions.hex_4b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypeCharacterConjugateInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.TypeCharacterConjugateInverse

theorem GlobalTheory.TypeCharacterConjugateInverse.toSquareBlock_mul_of_blockTriangular {r : ℕ} {k : Type} [Field k] {A B : Matrix (Fin r) (Fin r) k}
    {b : Fin r → Fin r} (hA : A.BlockTriangular b) (hB : B.BlockTriangular b) (c : Fin r)
    [Fintype {i : Fin r // b i = c}] :
    A.toSquareBlock b c * B.toSquareBlock b c = (A * B).toSquareBlock b c := by sorry
