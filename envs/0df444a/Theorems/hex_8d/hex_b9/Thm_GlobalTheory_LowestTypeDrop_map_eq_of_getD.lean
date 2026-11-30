-- Prove2me | Theorems.hex_8d.hex_b9.Thm_GlobalTheory_LowestTypeDrop_map_eq_of_getD
-- name    : GlobalTheory.LowestTypeDrop.map_eq_of_getD
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:43:00.942764+00:00
-- url     : https://prove2.me/theorems/8db95ca5-7cbd-5200-be1f-d74161361962
-- title:
--   Lowest Type Drop: map eq of get D
-- statement:
--   The Lowest Type Drop construction uses the map eq of get D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L136-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L136-L143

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

theorem GlobalTheory.LowestTypeDrop.map_eq_of_getD {n : ℕ} (S T : List ℚ) (F : ℚ → ℚ) (hS : S.length = n) (hT : T.length = n)
    (h : ∀ i : Fin n, F (S.getD i 0) = T.getD i 0) : S.map F = T := by sorry
