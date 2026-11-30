-- Prove2me | Theorems.hex_7e.hex_41.Thm_GlobalTheory_TypeCharacterConjugateInverse_toSquareBlock_mul_inv
-- name    : GlobalTheory.TypeCharacterConjugateInverse.toSquareBlock_mul_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T17:02:46.98935+00:00
-- url     : https://prove2.me/theorems/7e412dbd-589d-4e27-a590-906e9d44174c
-- title:
--   Type Character Conjugate Inverse: to Square Block mul inv
-- statement:
--   The Type Character Conjugate Inverse construction uses the to Square Block mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TypeCharacterConjugateInverse.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TypeCharacterConjugateInverse.lean#L30-L38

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

theorem GlobalTheory.TypeCharacterConjugateInverse.toSquareBlock_mul_inv {r : ℕ} {k : Type} [Field k] {b : Fin r → Fin r} (z : GL (Fin r) k)
    (hz : (z : Matrix (Fin r) (Fin r) k).BlockTriangular b) (c : Fin r)
    [Fintype {i : Fin r // b i = c}] [DecidableEq {i : Fin r // b i = c}] :
    (z : Matrix (Fin r) (Fin r) k).toSquareBlock b c *
      ((z⁻¹ : GL (Fin r) k) : Matrix (Fin r) (Fin r) k).toSquareBlock b c = 1 := by sorry
