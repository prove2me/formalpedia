-- Prove2me | Theorems.hex_4b.hex_24.Thm_GlobalTheory_LowestTypeDrop_bound_neg
-- name    : GlobalTheory.LowestTypeDrop.bound_neg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:40:20.880746+00:00
-- url     : https://prove2.me/theorems/4b2433af-c619-5a0d-81c0-dc407803dce4
-- title:
--   Lowest Type Drop: bound neg
-- statement:
--   The Lowest Type Drop construction uses the bound neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L104-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L104-L134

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

theorem GlobalTheory.LowestTypeDrop.bound_neg (A B C D : List ℚ) (m : ℚ) (hB : B.Nodup) (hBm : ∀ e ∈ B, ∃ k : ℕ, e = -m - k)
    (hA : ∀ e ∈ A, -m < e) (hC : ∀ e ∈ C, -m < e) (x : ℚ) (hx : x ∈ B) :
    x + rl (A ++ B) (C ++ D) x ≤
      -(m + C.length - A.length + ((A.length : ℚ) + B.length - C.length - D.length - 1) / 2) := by sorry
