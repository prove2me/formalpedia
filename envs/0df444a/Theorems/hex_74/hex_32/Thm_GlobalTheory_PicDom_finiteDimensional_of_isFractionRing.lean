-- Prove2me | Theorems.hex_74.hex_32.Thm_GlobalTheory_PicDom_finiteDimensional_of_isFractionRing
-- name    : GlobalTheory.PicDom.finiteDimensional_of_isFractionRing
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T18:49:59.008971+00:00
-- url     : https://prove2.me/theorems/74329096-e44d-4228-8aaf-a80416b22c36
-- title:
--   Pic Dom: finite Dimensional of is Fraction Ring
-- statement:
--   The Pic Dom construction uses the finite Dimensional of is Fraction Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicIsOfFinOrderOfFiniteInt.lean#L31-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicIsOfFinOrderOfFiniteInt.lean#L31-L63

import Mathlib
import Definitions.hex_a4.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOfFinOrderOfIsOfFinOrderMapRingHomStatement
import Definitions.hex_66.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicIsOfFinOrderOfFiniteInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.PicDom
variable (B : Type) [CommRing B] [IsDomain B] [Module.Finite ℤ B] [CharZero B]

theorem GlobalTheory.PicDom.finiteDimensional_of_isFractionRing (K : Type) [Field K] [Algebra B K] [IsFractionRing B K] [CharZero K] :
    FiniteDimensional ℚ K := by sorry
