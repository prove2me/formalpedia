-- Prove2me | Theorems.hex_59.hex_6a.Thm_GlobalTheory_LowestTypeDrop_down_coset
-- name    : GlobalTheory.LowestTypeDrop.down_coset
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:40:26.552902+00:00
-- url     : https://prove2.me/theorems/596a1895-4bfd-54da-b024-4a4209bcb7b3
-- title:
--   Lowest Type Drop: down coset
-- statement:
--   The Lowest Type Drop construction uses the down coset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L213-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestTypeNotJointShapeSmallerPairs.lean#L213-L218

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

theorem GlobalTheory.LowestTypeDrop.down_coset (t : ℕ) (e : ℚ) (hk : ∃ k : ℤ, e = ((t : ℚ) + 1) / 2 + k)
    (h : e ≤ -(((t : ℚ) + 1) / 2)) : ∃ k : ℕ, e = -(((t : ℚ) + 1) / 2) - k := by sorry
