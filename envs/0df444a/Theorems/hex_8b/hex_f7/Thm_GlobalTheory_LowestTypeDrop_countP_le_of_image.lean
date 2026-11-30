-- Prove2me | Theorems.hex_8b.hex_f7.Thm_GlobalTheory_LowestTypeDrop_countP_le_of_image
-- name    : GlobalTheory.LowestTypeDrop.countP_le_of_image
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:55:24.477601+00:00
-- url     : https://prove2.me/theorems/8bf703c0-3709-52e8-9af2-6526f44367ae
-- title:
--   Lowest Type Drop: count P le of image
-- statement:
--   The Lowest Type Drop construction uses the count P le of image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L61-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L61-L70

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

theorem GlobalTheory.LowestTypeDrop.countP_le_of_image (A : List ℚ) (hA : A.Nodup) (P : ℚ → Bool) (N : ℕ) (φ : ℕ → ℚ)
    (h : ∀ e ∈ A, P e = true → ∃ k < N, e = φ k) : A.countP P ≤ N := by sorry
