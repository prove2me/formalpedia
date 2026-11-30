-- Prove2me | Theorems.hex_9c.hex_1a.Thm_GlobalTheory_dvr_matrix_exists_leftInverse_of_saturated
-- name    : GlobalTheory.dvr_matrix_exists_leftInverse_of_saturated
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:20:23.093014+00:00
-- url     : https://prove2.me/theorems/9c1a4e98-c40a-5e67-8ac2-71221d4f88ff
-- title:
--   Global Theory: dvr matrix exists left Inverse of saturated
-- statement:
--   The Global Theory construction uses the dvr matrix exists left Inverse of saturated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeftInverseOfIntegralSolutions.lean#L7-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeftInverseOfIntegralSolutions.lean#L7-L73

import Mathlib
import Definitions.hex_5c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftInverseOfIntegralSolutions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Matrix IsLocalRing

theorem GlobalTheory.dvr_matrix_exists_leftInverse_of_saturated
    (V Fr : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field Fr]
    [Algebra V Fr] [IsFractionRing V Fr] (n m : ℕ) (A : Matrix (Fin n) (Fin m) V)
    (hA : ∀ (cf : Fin m → Fr) (b : Fin n → V),
      (A.map (algebraMap V Fr)).mulVec cf = (fun j => algebraMap V Fr (b j)) →
        ∀ i, ∃ a : V, algebraMap V Fr a = cf i) :
    ∃ B : Matrix (Fin m) (Fin n) V, B * A = 1 := by sorry
