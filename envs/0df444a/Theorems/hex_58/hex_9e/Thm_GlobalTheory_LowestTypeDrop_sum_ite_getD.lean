-- Prove2me | Theorems.hex_58.hex_9e.Thm_GlobalTheory_LowestTypeDrop_sum_ite_getD
-- name    : GlobalTheory.LowestTypeDrop.sum_ite_getD
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:55:05.506642+00:00
-- url     : https://prove2.me/theorems/589e317a-a6c1-5f4a-94c9-da9988389437
-- title:
--   Lowest Type Drop: sum ite get D
-- statement:
--   The Lowest Type Drop construction uses the sum ite get D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L12-L20

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_ef.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestTypeNotJointShapeSmallerPairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.LowestTypeDrop

theorem GlobalTheory.LowestTypeDrop.sum_ite_getD (L : List ℚ) (P : ℚ → Prop) [DecidablePred P] :
    (∑ j : Fin L.length, if P (L.getD j 0) then 1 else 0) = L.countP (fun e => decide (P e)) := by sorry
