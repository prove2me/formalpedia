-- Prove2me | Theorems.hex_a3.hex_53.Thm_GlobalTheory_pic_eq_one_of_forall_isMaximal
-- name    : GlobalTheory.pic_eq_one_of_forall_isMaximal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:34:07.859252+00:00
-- url     : https://prove2.me/theorems/a353dc52-e54b-5150-a2f8-59c03f6fe9fd
-- title:
--   Global Theory: pic eq one of forall is Maximal
-- statement:
--   The Global Theory construction uses the pic eq one of forall is Maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicEqOneOfForallPrimeMaximal.lean#L137-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicEqOneOfForallPrimeMaximal.lean#L137-L143

import Mathlib
import Definitions.hex_22.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicEqOneOfForallPrimeMaximal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PrimeSpectrum
open GlobalTheory
variable {R : Type} [CommRing R]

theorem GlobalTheory.pic_eq_one_of_forall_isMaximal :
    ∀ (R : Type) [CommRing R], (∀ P : Ideal R, P.IsPrime → P.IsMaximal) →
      ∀ c : CommRing.Pic R, c = 1 := by sorry
