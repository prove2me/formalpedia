-- Prove2me | Theorems.hex_8b.hex_14.Thm_GlobalTheory_LowestTypeDrop_len_neg
-- name    : GlobalTheory.LowestTypeDrop.len_neg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:40:23.635582+00:00
-- url     : https://prove2.me/theorems/8b1443a0-2a7a-54e9-951c-9a3c067a3b6c
-- title:
--   Lowest Type Drop: len neg
-- statement:
--   The Lowest Type Drop construction uses the len neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L178-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L178-L191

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

theorem GlobalTheory.LowestTypeDrop.len_neg (A B : List ℚ) (F : ℚ → ℚ) (a b : List ℤ) (k : ℕ) (ha : ∀ v ∈ a, 0 < v)
    (h : (A ++ B).map F = pad a k b) (hF : ∀ x ∈ B, F x < 0) : B.length ≤ b.length := by sorry
