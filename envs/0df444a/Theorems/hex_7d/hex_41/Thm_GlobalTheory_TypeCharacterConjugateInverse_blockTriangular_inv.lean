-- Prove2me | Theorems.hex_7d.hex_41.Thm_GlobalTheory_TypeCharacterConjugateInverse_blockTriangular_inv
-- name    : GlobalTheory.TypeCharacterConjugateInverse.blockTriangular_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:47:34.347307+00:00
-- url     : https://prove2.me/theorems/7d41aac4-c3e8-5ac2-85f6-48c0693956fd
-- title:
--   Type Character Conjugate Inverse: block Triangular inv
-- statement:
--   The Type Character Conjugate Inverse construction uses the block Triangular inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TypeCharacterConjugateInverse.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TypeCharacterConjugateInverse.lean#L23-L28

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

theorem GlobalTheory.TypeCharacterConjugateInverse.blockTriangular_inv {r : ℕ} {k : Type} [Field k] {b : Fin r → Fin r} (z : GL (Fin r) k)
    (hz : (z : Matrix (Fin r) (Fin r) k).BlockTriangular b) :
    ((z⁻¹ : GL (Fin r) k) : Matrix (Fin r) (Fin r) k).BlockTriangular b := by sorry
