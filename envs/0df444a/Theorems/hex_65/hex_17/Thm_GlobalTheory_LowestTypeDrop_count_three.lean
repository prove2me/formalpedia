-- Prove2me | Theorems.hex_65.hex_17.Thm_GlobalTheory_LowestTypeDrop_count_three
-- name    : GlobalTheory.LowestTypeDrop.count_three
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:55:05.50106+00:00
-- url     : https://prove2.me/theorems/65178031-a1f6-5309-8b71-e9a0f53ba145
-- title:
--   Lowest Type Drop: count three
-- statement:
--   The Lowest Type Drop construction uses the count three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L50-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L50-L59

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

theorem GlobalTheory.LowestTypeDrop.count_three (L : List ℚ) (x : ℚ) :
    L.countP (fun e => decide (e < x)) + L.countP (fun e => decide (x < e)) + L.count x = L.length := by sorry
